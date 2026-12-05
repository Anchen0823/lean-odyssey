import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 1
Title "把导数证书读成数值等式"
Introduction "分析之海的测量师想从一条位置曲线 f 中读出参考时刻 a 的瞬时变化率。已有一份证明，说明该处的导数是 m。\n\n`HasDerivAt f m a` 表示函数 f 在 a 处可导，且导数等于 m；`deriv f a` 则是导函数在 a 处的取值。前者是一份包含可导性和导数值的证书，后者是一个实数。"

Statement (f : ℝ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) : deriv f a = m := by
  Hint "查看 hf 的类型。目标只需要从导数证书中读出一个等式。"
  Hint (hidden := true) "使用 `exact hf.deriv`。"
  exact hf.deriv

Conclusion "`hf.deriv` 将导数证书转化为数值等式。构造证明时往往先组合 HasDerivAt，最后才取出 deriv 的值。"

/-- 从点导数证书读出标准导函数的数值。 -/
TheoremDoc HasDerivAt.deriv as "HasDerivAt.deriv" in "微分与积分"
NewTheorem HasDerivAt.deriv

/-- 函数在指定点有给定导数的命题。 -/
DefinitionDoc HasDerivAt as "HasDerivAt" in "极限与微积分"

/-- 实函数在一点的标准导数值。 -/
DefinitionDoc deriv as "deriv" in "极限与微积分"
NewDefinition HasDerivAt deriv
