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
Introduction "分辨 HasDerivAt 的函数、导数候选和取导点，把证书转成导函数的取值。\n\n相关练习：[沿着复合逆向选择两个半径](../continuity/6)。"

Statement (f : ℝ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) : deriv f a = m := by
  Hint "读取 hf.deriv 即可得到标准导函数在 a 处的值。输入 `exact hf.deriv`。"
  Hint (hidden := true) "用 exact hf.deriv。"
  exact hf.deriv

Conclusion "带证书的关系可以参与运算，导函数则方便写方程。"

/-- 从点导数证书读出标准导函数的数值。 -/
TheoremDoc HasDerivAt.deriv as "HasDerivAt.deriv" in "微分与积分"
NewTheorem HasDerivAt.deriv

/-- 函数在指定点有给定导数的命题。 -/
DefinitionDoc HasDerivAt as "HasDerivAt" in "极限与微积分"

/-- 实函数在一点的标准导数值。 -/
DefinitionDoc deriv as "deriv" in "极限与微积分"
NewDefinition HasDerivAt deriv
