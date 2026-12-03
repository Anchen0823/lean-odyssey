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
Introduction "给乘积的导数配对，读出每一项里哪一个因子被求导。\n\n相关练习：[仿射函数的斜率](../derivatives/3)。"

Statement (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) : HasDerivAt (fun x => f x*g x) (p*g a + f a*q) a := by
  Hint "用 hf.mul hg，留意 f a 与 g a 都在同一点取值。输入 `exact hf.fun_mul hg`。"
  Hint (hidden := true) "HasDerivAt.mul 的结论中，第一个斜率与第二个函数值相乘。"
  exact hf.fun_mul hg

Conclusion "一阶变化分别来自第一个因子或第二个因子的变化。"

/-- 将两个导数证书组合为乘积法则。 -/
TheoremDoc HasDerivAt.mul as "HasDerivAt.mul" in "微分与积分"

/-- 对写成逐点乘积的函数使用乘法求导法则。 -/
TheoremDoc HasDerivAt.fun_mul as "HasDerivAt.fun_mul" in "微分与积分"
NewTheorem HasDerivAt.mul HasDerivAt.fun_mul
