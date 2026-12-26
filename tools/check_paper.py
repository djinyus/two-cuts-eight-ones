"""Read the example and the two finite tables from the LaTeX source."""
from itertools import product
from pathlib import Path
import re
from intervals import coverage


def require(condition, label):
    if not condition:
        raise ValueError(f"Check failed for {label}")


def example(tex, center):
    pieces, word, marking, root = re.findall(r"\\texttt\{([01|RB]{15,})\}", tex)
    A, B, C = pieces.split("|")
    require((len(A),len(A+B)) == (7,15), "cut positions")
    require(A+B+C == "".join("0"*g+"1" for g in center), "U0")
    require(word == B+A+C and len(word) == len(marking), "reassembly")
    require(set(marking) == {"R","B"}, "marking alphabet")
    for color in "RB":
        copy = "".join(x for x,t in zip(word,marking) if t == color)
        require(copy == root, f"subsequence {color}")
    print("Both subsequences spell", root)


def check_prices(tex, center):
    signs = {"+":1,"-":-1,"0":0}
    prices = {}
    for line in tex.splitlines():
        # One pair of five-coordinate price vectors per line.
        if not re.match(r"^\d\s*&[+0-]&", line):
            continue
        row = line.strip("\\").replace(" ","").split("&")
        require(len(row)==12, "price row")
        for j in [0,6]:
            prices[int(row[j])] = [signs[x] for x in row[j+1:j+6]]
    require(set(prices) == set(range(1,9)), "price index set")

    # Generate the balanced orders independently of the search program.
    orders = set()
    for marks in product("RB",repeat=8):
        if marks.count("R")==4 and all(2*marks[:i].count("R")>=i for i in range(9)):
            orders.add("".join(marks))
    rows = re.findall(r"\\texttt\{([RB]{8})\}((?:&\d){8})",tex)
    require(len(rows)==14 and {m for m,_ in rows}==orders, "all Dyck orders")
    scores = []
    for marks,indices in rows:
        for h,index in enumerate(map(int,indices[1:].split("&"))):
            p = prices[index]
            score = center[h]*max(abs(p[0]),abs(p[4]))
            for t in range(1,8):
                r = marks[:t].count("R")
                b = t-r
                score += center[(h+t)%8]*max(p[r],-p[b])
            require(score<0, (marks,h,p,score))
            scores.append(score)
    require(scores[0] == -6, "worked price example")
    print(len(scores), "negative price bounds. Maximum", max(scores))


def check_cover(tex):
    # The five sets of comparisons in the paper, with spaces removed.
    labels = [r"d\lea,e\leb,c<s", r"d\lea,e\leb,c=s", r"d\lea,e\leb,s<c",
              r"a\led,e\leb", r"d\lea,b\lee"]
    block = tex.split("Tests, in verification order & Branches")[1].split(r"\bottomrule")[0]
    shown = []
    for line in block.splitlines():
        if r"\Dtest_" not in line:
            continue
        label, row, count = line.rstrip("\\").split("&")
        key = label.replace("\\ ", "").replace(" ", "").strip("$")
        require(key == labels[len(shown)], "region label")
        tags = " ".join(x+i for x,i in re.findall(r"\\([DFG])test_(\d)",row))
        shown.append((len(shown)+1,tags,int(count)))
    computed = list(coverage())
    require(len(computed)==5 and shown==computed,"layout orders and branch counts")
    for i, tags, count in computed:
        print(f"Row {i} ({tags}) excludes {count} branches.")


def main():
    tex = (Path(__file__).resolve().parents[1]/"paper"/"TwoCuts.tex").read_text("utf-8")
    center = (9,5,0,9,2,1,0,0)
    require("C=(9,5,0,9,2,1,0,0)" in tex,"center")
    example(tex,center)
    check_prices(tex,center)
    check_cover(tex)
    print("Manuscript checks passed.")


if __name__ == "__main__":
    main()
