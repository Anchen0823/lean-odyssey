import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 3
Title "仿射函数的斜率"
Introduction "将直线拆成伸缩与平移，证明截距 d 不影响斜率。\n\n相关练习：[同一点的两个斜率](../derivatives/2)。"

Statement (c d a : ℝ) : HasDerivAt (fun x : ℝ => c*x+d) c a := by
  Hint "用 hasDerivAt_const_mul 处理 c*x，再加入常数项。输入 `simpa using (hasDerivAt_const_mul c (x := a)).fun_add (hasDerivAt_const a d)`。"
  Hint (hidden := true) "加入常数函数的导数后，化简 c+0。"
  simpa using (hasDerivAt_const_mul c (x := a)).fun_add (hasDerivAt_const a d)

Conclusion "在任何点，线性部分的系数都是同一个 c。"

/-- 函数 x ↦ c*x 的导数恒为 c。 -/
TheoremDoc hasDerivAt_const_mul as "hasDerivAt_const_mul" in "微分与积分"

/-- 常函数在任何点的导数为零。 -/
TheoremDoc hasDerivAt_const as "hasDerivAt_const" in "微分与积分"

/-- 逐点相加的两个函数可以逐项求导。 -/
TheoremDoc HasDerivAt.fun_add as "HasDerivAt.fun_add" in "微分与积分"
NewTheorem hasDerivAt_const_mul hasDerivAt_const HasDerivAt.fun_add
