import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 1
Title "已知误差方向"
Introduction "绘图师把参考点记为 c，船的位置记为 x。已知船在参考点右侧，即 `c ≤ x`，现在要计算两点之间的距离。\n\n绝对值表示大小而非方向。若差 x - c 已经非负，它的绝对值就等于原来的差。"

Statement (x c : ℝ) (h : c ≤ x) : |x - c| = x - c := by
  Hint "`abs_of_nonneg` 需要绝对值内部的表达式非负：这里应当证明 `0 ≤ x - c`。"
  Hint (hidden := true) "假设 h 给出 c ≤ x，可用 `exact abs_of_nonneg (by linarith)`。"
  exact abs_of_nonneg (by linarith)

Conclusion "右侧距离直接写成 x - c。消去绝对值前先确定内部表达式的符号；下一关将处理相反方向。"

/-- 当 t 非负时，把 |t| 改写成 t。 -/
TheoremDoc abs_of_nonneg as "abs_of_nonneg" in "绝对值与距离"
NewTheorem abs_of_nonneg
