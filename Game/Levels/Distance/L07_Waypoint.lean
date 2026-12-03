import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 7
Title "经过中间点"
Introduction "借助中间点 y 的两个已知误差，控制 x 与 z 的距离。\n\n相关练习：[合并两项误差](../distance/6)。"

Statement (x y z r s : ℝ) (hxy : |x - y| ≤ r) (hyz : |y - z| ≤ s) : |x - z| ≤ r + s := by
  Hint "先写出经过 y 的折线路程。输入 `have route := abs_sub_le x y z`。"
  Hint (hidden := true) "abs_sub_le x y z 把 x 到 z 的距离写成一个可比较的上界。"
  have route := abs_sub_le x y z
  Hint (strict := true) "这一步可用 `le_trans`。连接 a ≤ b 与 b ≤ c。"
  Hint (strict := true) (hidden := true) "输入 `exact le_trans {route} (add_le_add hxy hyz)`。"
  exact le_trans route (add_le_add hxy hyz)

Conclusion "折线的两段长度可以分别估计，再合并成端点距离的上界。"

/-- 三点距离的三角不等式，第二个参数是中间点。 -/
TheoremDoc abs_sub_le as "abs_sub_le" in "序与不等式"
NewTheorem abs_sub_le
