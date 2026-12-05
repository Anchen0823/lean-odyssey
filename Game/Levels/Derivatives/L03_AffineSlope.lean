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
Introduction "测量站校准一台仿射仪器：输入 x，输出 c*x+d。工程师想证明它在任何参考点 a 的变化率都是 c。\n\n将函数拆成伸缩项 c*x 与常数项 d。伸缩项的导数为 c，常数项的导数为零，再使用导数的加法法则组合两份证书。"

Statement (c d a : ℝ) : HasDerivAt (fun x : ℝ => c*x+d) c a := by
  Hint "`hasDerivAt_const_mul c (x := a)` 给出伸缩项的证书，`hasDerivAt_const a d` 给出常数项的证书。"
  Hint (hidden := true) "用 `.fun_add` 合并，再用 `simpa` 将导数 c+0 化简为 c。"
  simpa using (hasDerivAt_const_mul c (x := a)).fun_add (hasDerivAt_const a d)

Conclusion "平移输出不会改变变化率。仿射函数在所有点的导数都等于一次项的系数 c。"

/-- 函数 x ↦ c*x 的导数恒为 c。 -/
TheoremDoc hasDerivAt_const_mul as "hasDerivAt_const_mul" in "微分与积分"

/-- 常函数在任何点的导数为零。 -/
TheoremDoc hasDerivAt_const as "hasDerivAt_const" in "微分与积分"

/-- 逐点相加的两个函数可以逐项求导。 -/
TheoremDoc HasDerivAt.fun_add as "HasDerivAt.fun_add" in "微分与积分"
NewTheorem hasDerivAt_const_mul hasDerivAt_const HasDerivAt.fun_add
