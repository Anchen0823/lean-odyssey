import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 2
Title "从中心向左量距离"
Introduction "点移到中心左侧，写出距离的非负表达式。"

Statement (x c : ℝ) (h : x ≤ c) : |x - c| = c - x := by
  Hint "此处 x - c 非正；绝对值会取其相反数。"
  Hint (hidden := true) "用 abs_of_nonpos，再验证 -(x-c) 与 c-x 相等。"
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

Conclusion "左右两侧的距离都非负，减法顺序随位置改变。"

/-- 当 t 非正时，把 |t| 改写成 -t。 -/
TheoremDoc abs_of_nonpos as "abs_of_nonpos" in "绝对值与距离"
NewTheorem abs_of_nonpos
