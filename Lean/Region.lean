import Criteria
namespace Shuf.Gaps
variable {q s a b c d e : ℕ}
set_option maxHeartbeats 1600000 in
theorem sectionc₁ (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (hc : d ≤ a ∧ e ≤ b ∧ c < s)
    (hD0 : ¬ DC q s a b c d e)
    (hF2 : ¬ FC q b c d e s a)
    (hF1 : ¬ FC q a b c d e s)
    (hG2 : ¬ GC q b c d e s a)
    (hF4 : ¬ FC q d e s a b c)
    (hG5 : ¬ GC q e s a b c d) : False := by
  unfold DC FC GC at *
  grind (splits := 48)

set_option maxHeartbeats 1600000 in
theorem sectionc₂ (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (hc : d ≤ a ∧ e ≤ b ∧ s = c)
    (hD1 : ¬ DC q a b c d e s)
    (hD2 : ¬ DC q b c d e s a)
    (hD0 : ¬ DC q s a b c d e) : False := by
  unfold DC at *
  grind (splits := 48)

set_option maxHeartbeats 1600000 in
theorem sectionc₃ (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (hc : d ≤ a ∧ e ≤ b ∧ s < c)
    (hF4 : ¬ FC q d e s a b c)
    (hF3 : ¬ FC q c d e s a b)
    (hD3 : ¬ DC q c d e s a b)
    (hD1 : ¬ DC q a b c d e s)
    (hG2 : ¬ GC q b c d e s a)
    (hD0 : ¬ DC q s a b c d e) : False := by
  unfold FC DC GC at *
  grind (splits := 48)

set_option maxHeartbeats 1600000 in
theorem sectionc₄ (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (hc : a ≤ d ∧ e ≤ b)
    (hG2 : ¬ GC q b c d e s a)
    (hF4 : ¬ FC q d e s a b c)
    (hD3 : ¬ DC q c d e s a b)
    (hD2 : ¬ DC q b c d e s a)
    (hD0 : ¬ DC q s a b c d e) : False := by
  unfold GC FC DC at *
  grind (splits := 48)

set_option maxHeartbeats 1600000 in
theorem sectionc₅ (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (hc : d ≤ a ∧ b ≤ e)
    (hD1 : ¬ DC q a b c d e s)
    (hD3 : ¬ DC q c d e s a b)
    (hF1 : ¬ FC q a b c d e s)
    (hD0 : ¬ DC q s a b c d e)
    (hG5 : ¬ GC q e s a b c d) : False := by
  unfold DC FC GC at *
  grind (splits := 48)
end Shuf.Gaps
