import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 4
Title "两个随点变化的因子"
Introduction "两台仪器分别输出 f x 与 g x，调度员使用两者的乘积作为总读数。已知 f、g 在 a 处的导数分别是 p、q，需要构造乘积函数的导数证书。\n\n乘积法则中的每一项只有一个因子被求导，另一个因子仍在 a 处取原函数值。"

Statement (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) : HasDerivAt (fun x => f x*g x) (p*g a + f a*q) a := by
  Hint "根据乘积法则，第一项是 p * g a，第二项是 f a * q。两份已有证书正好能提供这些量。"
  Hint (hidden := true) "使用 `exact hf.fun_mul hg`，它直接处理两个函数的逐点乘积。"
  exact hf.fun_mul hg

Conclusion "乘积的导数有两项：一个来自 f 的变化，另一个来自 g 的变化。两个函数的导数证书必须对应同一个参考点。"

/-- 将两个导数证书组合为乘积法则。 -/
TheoremDoc HasDerivAt.mul as "HasDerivAt.mul" in "微分与积分"

/-- 对写成逐点乘积的函数使用乘法求导法则。 -/
TheoremDoc HasDerivAt.fun_mul as "HasDerivAt.fun_mul" in "微分与积分"
NewTheorem HasDerivAt.mul HasDerivAt.fun_mul
