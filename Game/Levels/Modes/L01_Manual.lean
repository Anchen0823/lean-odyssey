import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

World "Modes"
Level 1
Title "底层练习 · 两边之差"
Introduction "用代数大陆 A03 的原命题练习手动拆解。先把序关系化为差非负，再证差是平方。可以用 ring 验证多项式恒等式。标准游戏规则会检查本关直接使用的策略。\n\n若 `f : A → B` 且目标是 B，输入 `apply f` 会把目标换成 A。这样可以从目标倒推还缺哪一项。\n\n相关练习：[从平方读出不等式](../algebra/3)。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "先用 sub_nonneg 的一个方向，把不等式换成一个非负目标。输入 `apply sub_nonneg.mp`。"
  Hint (hidden := true) "apply sub_nonneg.mp 后，给目标中的差另写一个平方形式的等式。"
  apply sub_nonneg.mp
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have hid : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring`。"
  have hid : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring
  Hint "用 {hid} 改写，然后选择能够证明平方非负的引理。输入 `rw [{hid}]`。"
  rw [hid]
  Hint (strict := true) "这一步可用 `sq_nonneg`。任意实数的平方非负。将底数作为参数。"
  Hint (strict := true) (hidden := true) "输入 `exact sq_nonneg (a - b)`。"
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
