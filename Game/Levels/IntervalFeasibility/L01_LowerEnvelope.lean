import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 1
Title "合并两个下界"
Introduction "绘图师准备为狭窄水道选择通航位置 x。两份安全条例分别要求它不小于 a 和 b。\n\n若要将两项要求压缩成一个下界，就必须取其中更严格的一个，即 `max a b`。本关要证明压缩后的约束与原来两项完全等价。"

Statement (a b x : ℝ) : (a ≤ x ∧ b ≤ x) ↔ max a b ≤ x := by
  Hint "`max_le_iff` 将最大值的上界写成两个不等式的合取。检查等价式的方向。"
  Hint (hidden := true) "`exact max_le_iff.symm`。"
  exact max_le_iff.symm

Conclusion "合并下界没有丢失信息。只要 x 不小于最大下界，就能恢复每条原始下界；反方向也成立。"

/-- 最大值的上界同时约束两个输入。 -/
TheoremDoc max_le_iff as "max_le_iff" in "区间约束与可行解"
NewTheorem max_le_iff
