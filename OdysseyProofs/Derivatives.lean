import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

namespace OdysseyTest.Derivatives

/-- 把导数证书读成数值等式 -/
theorem readSlope (f : ℝ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) : deriv f a = m := by
  exact hf.deriv

/-- 同一点的两个斜率 -/
theorem uniqueSlope (f : ℝ → ℝ) (a m n : ℝ) (hm : HasDerivAt f m a) (hn : HasDerivAt f n a) : m = n := by
  exact hm.unique hn

/-- 仿射函数的斜率 -/
theorem affineSlope (c d a : ℝ) : HasDerivAt (fun x : ℝ => c*x+d) c a := by
  simpa using ((hasDerivAt_id a).const_mul c).add_const d

/-- 两个随点变化的因子 -/
theorem productSlope (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) : HasDerivAt (fun x => f x*g x) (p*g a + f a*q) a := by
  exact hf.fun_mul hg

/-- 从乘积法则得到平方求导 -/
theorem squareRule (f : ℝ → ℝ) (a p : ℝ) (hf : HasDerivAt f p a) : HasDerivAt (fun x => f x ^ 2) (2*f a*p) a := by
  simpa [mul_assoc] using hf.fun_pow 2

/-- 按取值点组合导数证书 -/
theorem chainRule (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q (f a)) : HasDerivAt (fun x => g (f x)) (q*p) a := by
  simpa only [Function.comp_def] using hg.comp a hf

/-- 可导性传递数列极限 -/
theorem passLimit (f : ℝ → ℝ) (u : ℕ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  apply Filter.Tendsto.comp hf.differentiableAt.continuousAt
  exact hu

/-- 挑战：平移再平方 -/
theorem shiftedSquare (a c : ℝ) : deriv (fun x : ℝ => (x+c)^2) a = 2*(a+c) := by
  have outer := hasDerivAt_pow 2 (a+c)
  have chain := outer.comp a ((hasDerivAt_id a).add_const c)
  simpa [Function.comp_def] using chain.deriv

/-- 挑战：确定二次函数的临界点 -/
theorem criticalPoint (a : ℝ) : deriv (fun x : ℝ => x^2-4*x+5) a = 0 ↔ a=2 := by
  have cert := ((hasDerivAt_pow 2 a).fun_sub ((hasDerivAt_id a).const_mul (4:ℝ))).fun_add (hasDerivAt_const a (5:ℝ))
  have slope : deriv (fun x : ℝ => x^2-4*x+5) a = 2*a-4 := by simpa using cert.deriv
  rw [slope]
  constructor <;> intro h <;> linarith

end OdysseyTest.Derivatives
