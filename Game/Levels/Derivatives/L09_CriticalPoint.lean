import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 9
Title "挑战：确定二次函数的临界点"
Introduction "构造整个二次函数的导数证书，再判断斜率何时为零。\n\n导数公式和斜率为零的条件是两个问题，核对目标要求交出哪几项。 需要回看相关练习时，可打开[可导性传递数列极限](../derivatives/7)。"

Statement (a : ℝ) : deriv (fun x : ℝ => x^2-4*x+5) a = 0 ↔ a=2 := by
  have cert := ((hasDerivAt_pow 2 a).fun_sub (hasDerivAt_const_mul (x := a) (4:ℝ))).add_const 5
  have slope : deriv (fun x : ℝ => x^2-4*x+5) a = 2*a-4 := by simpa using cert.deriv
  rw [slope]
  constructor <;> intro h <;> linarith

Conclusion "这个临界点来自一阶必要条件。确定极值还需要额外论证。"

/-- 逐点相减的两个函数可以逐项求导。 -/
TheoremDoc HasDerivAt.fun_sub as "HasDerivAt.fun_sub" in "微分与积分"
NewTheorem HasDerivAt.fun_sub
