import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 1
Title "合并两个下界"
Introduction "数 x 同时满足两个给定下界。把这组约束压缩成一个不等式，并证明双向等价。"

Statement (a b x : ℝ) : (a ≤ x ∧ b ≤ x) ↔ max a b ≤ x := by
  Hint "统一下界应当取两个要求中更大的一个。"
  Hint (hidden := true) "使用 max_le_iff，注意等价命题的方向。"
  exact max_le_iff.symm

Conclusion "合并后仍然保留原有每条不等式的信息。"

/-- 最大值的上界同时约束两个输入。 -/
TheoremDoc max_le_iff as "max_le_iff" in "区间约束与可行解"
NewTheorem max_le_iff
