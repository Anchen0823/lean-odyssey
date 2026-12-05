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
Introduction "组合平移、平方与导数取值，在符号点 a 计算斜率。\n\n输入点是变量 a，所以答案要对任意 a 给出相应斜率。 需要回看相关练习时，可打开[可导性传递数列极限](../derivatives/7)。"

Statement (a c : ℝ) : deriv (fun x : ℝ => (x+c)^2) a = 2*(a+c) := by
  have inner : HasDerivAt (fun x : ℝ => x+c) 1 a := (hasDerivAt_id a).add_const c
  have square := inner.fun_pow 2
  simpa using square.deriv

Conclusion "平移改变平方的取值点，内层导数依旧是一。"

/-- 幂函数在任意点的导数。 -/
TheoremDoc hasDerivAt_pow as "hasDerivAt_pow" in "微分与积分"

/-- 恒等函数的导数为一。 -/
TheoremDoc hasDerivAt_id as "hasDerivAt_id" in "微分与积分"

/-- 平移函数的值保留导数。 -/
TheoremDoc HasDerivAt.add_const as "HasDerivAt.add_const" in "微分与积分"

/-- 对逐点取自然数次幂的函数求导。 -/
TheoremDoc HasDerivAt.fun_pow as "HasDerivAt.fun_pow" in "微分与积分"
NewTheorem hasDerivAt_pow hasDerivAt_id HasDerivAt.add_const HasDerivAt.fun_pow
