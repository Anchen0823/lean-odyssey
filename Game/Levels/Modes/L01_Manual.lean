import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

World "Modes"
Level 1
Title "底层练习 · 两边之差"
Introduction "工坊师傅请你把代数大陆第 3 关的证明写成一份可逐步检查的维修记录，而不是把整个问题交给自动化。\n\n这关限制可用策略和定理。先用 `sub_nonneg.mp` 把不等式目标变成差非负，再用 `have` 记录一个等式，借助 `ring` 验证它，最后将平方非负用于改写后的目标。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "目标是 x ≤ y 形状的不等式。`sub_nonneg.mp` 能从 y - x ≥ 0 推出它；用 `apply` 将这个前提变成新目标。"
  Hint (hidden := true) "输入 `apply sub_nonneg.mp` 后，写出目标里的差等于 (a - b)² 的中间等式，用 `ring` 证明。"
  apply sub_nonneg.mp
  have hid : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring
  Hint "用 `rw [{hid}]` 将差换成平方。还记得哪条定理能证明任意实数的平方非负吗？"
  rw [hid]
  exact sq_nonneg (a - b)

Conclusion "这份记录显式说明了两个数学选择：取哪两项的差，以及为何该差是一个平方。即使后面用自动化缩短代码，也不应忽略这两个理由。"

/-- 用结论匹配目标的蕴含或引理，把它的前提变成子目标。 -/
TacticDoc apply
NewTactic apply
/-- 差 y - x 非负当且仅当 x ≤ y。 -/
TheoremDoc sub_nonneg as "sub_nonneg" in "序与不等式"
NewTheorem sub_nonneg
OnlyTactic apply «have» ring rw exact
OnlyTheorem sub_nonneg sq_nonneg
