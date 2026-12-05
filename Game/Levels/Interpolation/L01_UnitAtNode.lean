import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 1
Title "设计两点开关"
Introduction "在两个不同节点 x 和 y，证明同一因子分别取一和零。\n\n相关练习：[根表中的根数上界](../polynomialroots/7)。"

Statement {F : Type*} [Field F] (x y : F) (h : x ≠ y) : (basisDivisor x y).eval x=1 ∧ (basisDivisor x y).eval y=0 := by
  Hint "分别把因子代入两个节点。输入 `exact ⟨eval_basisDivisor_left_of_ne h,eval_basisDivisor_right⟩`。"
  Hint (hidden := true) "求左端值需要不同节点的证据，右端的值直接为零。"
  exact ⟨eval_basisDivisor_left_of_ne h,eval_basisDivisor_right⟩

Conclusion "这样的因子能保留一个样本，同时清除另一个。"

/-- 用于区分两个节点的一次插值因子。 -/
DefinitionDoc Lagrange.basisDivisor as "Lagrange.basisDivisor" in "多项式与插值"

/-- 基本因子在右节点取零。 -/
TheoremDoc Lagrange.eval_basisDivisor_right as "Lagrange.eval_basisDivisor_right" in "插值"

/-- 节点不同时基本因子在左节点取一。 -/
TheoremDoc Lagrange.eval_basisDivisor_left_of_ne as "Lagrange.eval_basisDivisor_left_of_ne" in "插值"
NewDefinition Lagrange.basisDivisor
NewTheorem Lagrange.eval_basisDivisor_right Lagrange.eval_basisDivisor_left_of_ne
