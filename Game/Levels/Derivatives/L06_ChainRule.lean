import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 6
Title "按取值点组合导数证书"
Introduction "在 f a 处取外函数的导数，在 a 处取内函数的导数，再组合一阶变化。\n\n相关练习：[从乘积法则得到平方求导](../derivatives/5)。"

Statement (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q (f a)) : HasDerivAt (fun x => g (f x)) (q*p) a := by
  Hint "外层求导的基点由内函数在 a 的取值决定。输入 `simpa only [Function.comp_def] using hg.comp a hf`。"
  Hint (hidden := true) "hg.comp a hf 的第一个显式参数是输入点 a。"
  simpa only [Function.comp_def] using hg.comp a hf

Conclusion "取值点不正确时，链式法则无法接上两个证书。"

/-- 沿正确的内外函数和取值点应用链式法则。 -/
TheoremDoc HasDerivAt.comp as "HasDerivAt.comp" in "微分与积分"

/-- 把函数复合展开为逐点应用的表达式。 -/
TheoremDoc Function.comp_def as "Function.comp_def" in "微分与积分"
NewTheorem HasDerivAt.comp Function.comp_def
