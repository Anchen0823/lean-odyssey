import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 3
Title "把一个误差界拆成两个"
Introduction "把绝对值上界还原成带方向的两个不等式。\n\n相关练习：[从中心向左量距离](../distance/2)。"

Statement (e r : ℝ) (h : |e| ≤ r) : -r ≤ e ∧ e ≤ r := by
  Hint "寻找形如 |e| ≤ r ↔ … 的等价引理。输入 `exact abs_le.mp h`。"
  Hint (hidden := true) "abs_le.mp 从绝对值一侧走向合取一侧。"
  exact abs_le.mp h

Conclusion "这一步同时给出了上误差和下误差的控制。"

/-- 绝对值上界等价于正反两个不等式。 -/
TheoremDoc abs_le as "abs_le" in "序与不等式"
NewTheorem abs_le
