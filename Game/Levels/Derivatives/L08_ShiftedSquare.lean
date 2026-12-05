import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 8
Title "挑战：平移再平方"
Introduction "测量站改变了误差公式：先将输入平移 c，再对结果平方。工程师要求你独立计算任意参考点 a 处的导数。\n\n这是本世界的挑战关。请证明 `deriv (fun x : ℝ => (x+c)^2) a` 等于题面给出的值。"

Statement (a c : ℝ) : deriv (fun x : ℝ => (x+c)^2) a = 2*(a+c) := by
  have inner : HasDerivAt (fun x : ℝ => x+c) 1 a := (hasDerivAt_id a).add_const c
  have square := inner.fun_pow 2
  simpa using square.deriv

Conclusion "平移后的内层导数仍为 1，但平方函数的取值点变成 a+c。组合导数证书再取出导函数值，就能得到 2*(a+c)。"

/-- 幂函数在任意点的导数。 -/
TheoremDoc hasDerivAt_pow as "hasDerivAt_pow" in "微分与积分"

/-- 恒等函数的导数为一。 -/
TheoremDoc hasDerivAt_id as "hasDerivAt_id" in "微分与积分"

/-- 平移函数的值保留导数。 -/
TheoremDoc HasDerivAt.add_const as "HasDerivAt.add_const" in "微分与积分"

/-- 对逐点取自然数次幂的函数求导。 -/
TheoremDoc HasDerivAt.fun_pow as "HasDerivAt.fun_pow" in "微分与积分"
NewTheorem hasDerivAt_pow hasDerivAt_id HasDerivAt.add_const HasDerivAt.fun_pow
