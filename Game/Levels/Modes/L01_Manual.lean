import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

World "Modes"
Level 1
Title "底层练习 · 两边之差"
Introduction "用代数大陆 A03 的原命题练习手动拆解。先把序关系化为差非负，再证差是平方。可以用 ring 验证多项式恒等式。标准游戏规则会检查本关直接使用的策略。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "先用 sub_nonneg 的一个方向，把不等式换成一个非负目标。"
  Hint (hidden := true) "apply sub_nonneg.mp 后，给目标中的差另写一个平方形式的等式。"
  apply sub_nonneg.mp
  have hid : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring
  Hint "用 {hid} 改写，然后选择能够证明平方非负的引理。"
  rw [hid]
  exact sq_nonneg (a - b)

Conclusion "手动路线的两个数学选择是减去较小的一侧，以及识别平方。"

/-- 用结论匹配目标的蕴含或引理，把它的前提变成子目标。 -/
TacticDoc apply
NewTactic apply
/-- 差 y - x 非负当且仅当 x ≤ y。 -/
TheoremDoc sub_nonneg as "sub_nonneg" in "序与不等式"
NewTheorem sub_nonneg
OnlyTactic apply «have» ring rw exact
OnlyTheorem sub_nonneg sq_nonneg
