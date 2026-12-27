import Sixteen

namespace HalfZero.Strips.Eighteen

def Kind0 (a b c d e _f _g _h : ℕ) :=
  b+c ≤ a ∧ b+c+e ≤ d

def Kind1 (a b c d e f g h : ℕ) :=
  b+c+d ≤ a ∧ c+d+e+g+h ≤ f

def Kind2 (a b c _d _e f g h : ℕ) :=
  b+c ≤ a ∧ f+g ≤ h

def Kind3 (a b c d e f g h : ℕ) :=
  a+b+d+e ≤ c ∧ d+e+g+h ≤ f

def Kind4 (a b c d e f g h : ℕ) :=
  a+b+d+e+f ≤ c ∧ e+f+g ≤ h

def Kind5 (a b c d e f g _h : ℕ) :=
  c+d+f+g ≤ e ∧ a+c+d ≤ b

def Kind6 (_a _b _c d e f g h : ℕ) :=
  d+f+g ≤ e ∧ f+g ≤ h

def Kind7 (a b c d e f g h : ℕ) :=
  d+e+f+h ≤ g ∧ a+c+d+e ≤ b

def Kind8 (_a b c d e f g h : ℕ) :=
  e+f+h ≤ g ∧ b+c+e+f ≤ d

set_option maxHeartbeats 6000000 in
lemma nine_types (a b c d e f g h : ℕ) (hbad : ¬Fits [a,b,c,d,e,f,g,h]) :
    Kind0 a b c d e f g h ∨
    Kind1 a b c d e f g h ∨
    Kind2 a b c d e f g h ∨
    Kind3 a b c d e f g h ∨
    Kind4 a b c d e f g h ∨
    Kind5 a b c d e f g h ∨
    Kind6 a b c d e f g h ∨
    Kind7 a b c d e f g h ∨
    Kind8 a b c d e f g h := by
  rcases le_total (b+c) (a) with h0|h0
  · rcases le_total (b+c+e) (d) with h1|h1
    · exact Or.inl (⟨(by clear * - h0; omega),(by clear * - h1; omega)⟩)
    · rcases le_total (f+g) (h) with h2|h2
      · exact Or.inr (Or.inr (Or.inl (⟨(by clear * - h0; omega),(by clear * - h2; omega)⟩)))
      · rcases le_total (f) (d+e+g+h) with h3|h3
        · exact (hbad (Or.inl (layout1111 a b c d e f g h 0
            (by clear * - h2; omega) (by clear * - h3; omega) (by clear * - h1; omega) (by clear * - h1 h2; omega) (by clear * - h0; omega) (by clear * - h0 h3; omega)))).elim
        · rcases le_total (f) (c+d+e+g+h) with h4|h4
          · exact (hbad (Or.inl (layout211 a b c d e f g h 0
              (by clear * - h3; omega) (by clear * - h3; omega) (by clear * - h2; omega) (by clear * - h4; omega) (by clear * - h0 h3; omega) (by clear * - h0 h3; omega) (by clear * - h0; omega)))).elim
          · rcases le_total (b+c+d) (a) with h5|h5
            · exact Or.inr (Or.inl (⟨(by clear * - h5; omega),(by clear * - h4; omega)⟩))
            · exact (hbad (Or.inr (layout121 0 a b c d e f g h
                (by clear * - h3; omega) (by clear * - h3; omega) (by clear * - h4; omega) (by clear * - h0; omega) (by clear * - h5; omega) (by clear * - h3 h5; omega)))).elim
  · rcases le_total (a+b+d+e) (c) with h1|h1
    · rcases le_total (d+e+g+h) (f) with h2|h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨(by clear * - h1; omega),(by clear * - h2; omega)⟩))))
      · rcases le_total (h) (f+g) with h3|h3
        · exact (hbad (Or.inl (layout1111 a b c d e f g h 0
            (by clear * - h3; omega) (by clear * - h2; omega) (by clear * - h1; omega) (by clear * - h1 h3; omega) (by clear * - h1; omega) (by clear * - h1 h2; omega)))).elim
        · rcases le_total (c) (a+b+d+e+f) with h4|h4
          · exact (hbad (Or.inr (layout112 0 a b c d e f g h
              (by clear * - h3; omega) (by clear * - h1 h3; omega) (by clear * - h1; omega) (by clear * - h4; omega) (by clear * - h0; omega) (by clear * - h1 h3; omega) (by clear * - h1; omega)))).elim
          · rcases le_total (e+f+g) (h) with h5|h5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(by clear * - h4; omega),(by clear * - h5; omega)⟩)))))
            · exact (hbad (Or.inl (layout121 a b c d e f g h 0
                (by clear * - h3; omega) (by clear * - h5; omega) (by clear * - h4; omega) (by clear * - h1; omega) (by clear * - h1; omega) (by clear * - h1 h5; omega)))).elim
    · rcases le_total (a+c+d) (b) with h2|h2
      · rcases le_total (c+d+f+g) (e) with h3|h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(by clear * - h3; omega),(by clear * - h2; omega)⟩))))))
        · rcases le_total (g) (e+f+h) with h4|h4
          · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
              (by clear * - h4; omega) (by clear * - h3; omega) (by clear * - h1; omega) (by clear * - h2 h4; omega) (by clear * - h0; omega) (by clear * - h2 h3; omega)))).elim
          · rcases le_total (b) (a+c+d+e) with h5|h5
            · exact (hbad (Or.inl (layout121 a b c d e f g h 0
                (by clear * - h4; omega) (by clear * - h4; omega) (by clear * - h2 h4; omega) (by clear * - h2; omega) (by clear * - h5; omega) (by clear * - h4 h5; omega)))).elim
            · rcases le_total (d+e+f+h) (g) with h6|h6
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(by clear * - h6; omega),(by clear * - h5; omega)⟩))))))))
              · exact (hbad (Or.inr (layout121 0 a b c d e f g h
                  (by clear * - h4; omega) (by clear * - h6; omega) (by clear * - h5; omega) (by clear * - h2; omega) (by clear * - h0; omega) (by clear * - h0 h6; omega)))).elim
      · rcases le_total (f+g) (h) with h3|h3
        · rcases le_total (d+f+g) (e) with h4|h4
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(by clear * - h4; omega),(by clear * - h3; omega)⟩)))))))
          · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
              (by clear * - h3; omega) (by clear * - h4; omega) (by clear * - h1; omega) (by clear * - h1 h3; omega) (by clear * - h0; omega) (by clear * - h0 h4; omega)))).elim
        · rcases le_total (b+c+e+f) (d) with h4|h4
          · rcases le_total (e+f+h) (g) with h5|h5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(by clear * - h5; omega),(by clear * - h4; omega)⟩))))))))
            · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
                (by clear * - h5; omega) (by clear * - h4; omega) (by clear * - h1; omega) (by clear * - h4 h5; omega) (by clear * - h0; omega) (by clear * - h0 h4; omega)))).elim
          · rcases le_total (f) (d+e+g+h) with h5|h5
            · rcases le_total (d+h) (b+c+e+f+g) with h6|h6
              · rcases le_total (b+f) (a+c+d+e+g+h) with h7|h7
                · exact (hbad (Or.inl (layout1111 a b c d e f g h 0
                    (by clear * - h3; omega) (by clear * - h5; omega) (by clear * - h4; omega) (by clear * - h6; omega) (by clear * - h2; omega) (by clear * - h7; omega)))).elim
                · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
                    (by clear * - h2 h7; omega) (by clear * - h2 h7; omega) (by clear * - h1; omega) (by clear * - h7; omega) (by clear * - h0; omega) (by clear * - h7; omega)))).elim
              · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
                  (by clear * - h4 h6; omega) (by clear * - h3 h6; omega) (by clear * - h1; omega) (by clear * - h6; omega) (by clear * - h0; omega) (by clear * - h0 h3 h6; omega)))).elim
            · exact (hbad (Or.inr (layout1111 0 a b c d e f g h
                (by clear * - h5; omega) (by clear * - h5; omega) (by clear * - h1; omega) (by clear * - h1 h5; omega) (by clear * - h0; omega) (by clear * - h0 h5; omega)))).elim

end HalfZero.Strips.Eighteen
