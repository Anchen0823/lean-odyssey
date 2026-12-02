import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 1
Title "已知误差方向"
Introduction "点在中心右侧。先确定差的符号，再去掉绝对值。"

Statement (x c : ℝ) (h : c ≤ x) : |x - c| = x - c := by
  Hint "目标的竖线包住 x - c。需要证明这个差非负。"
  Hint (hidden := true) "用 h 将 0 ≤ x - c 化为已知的线性不等式。"
  exact abs_of_nonneg (by linarith)

Conclusion "位置给出了符号，因此能选对绝对值的分支。"

/-- 当 t 非负时，把 |t| 改写成 t。 -/
TheoremDoc abs_of_nonneg as "abs_of_nonneg" in "绝对值与距离"
NewTheorem abs_of_nonneg
