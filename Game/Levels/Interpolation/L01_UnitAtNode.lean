import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 1
Title "设计两点开关"
Introduction "测量站只剩两个不同位置 x、y 的观测记录。工程师想设计一个在 x 处取 1、在 y 处取 0 的多项式因子。\n\n`basisDivisor x y` 是拉格朗日插值的基本因子。它使用两点的差进行归一化，所以需要 x≠y 才能保证在目标节点取 1。"

Statement {F : Type*} [Field F] (x y : F) (h : x ≠ y) : (basisDivisor x y).eval x=1 ∧ (basisDivisor x y).eval y=0 := by
  Hint "拆开合取，分别检查因子在 x 和 y 的求值定理。"
  Hint (hidden := true) "`exact ⟨eval_basisDivisor_left_of_ne h,eval_basisDivisor_right⟩`。"
  exact ⟨eval_basisDivisor_left_of_ne h,eval_basisDivisor_right⟩

Conclusion "这种因子能保留一个节点的样本，同时消除另一个节点的贡献。不同节点的条件保证归一化分母不为零。"

/-- 用于区分两个节点的一次插值因子。 -/
DefinitionDoc Lagrange.basisDivisor as "Lagrange.basisDivisor" in "多项式与插值"

/-- 基本因子在右节点取零。 -/
TheoremDoc Lagrange.eval_basisDivisor_right as "Lagrange.eval_basisDivisor_right" in "插值"

/-- 节点不同时基本因子在左节点取一。 -/
TheoremDoc Lagrange.eval_basisDivisor_left_of_ne as "Lagrange.eval_basisDivisor_left_of_ne" in "插值"
NewDefinition Lagrange.basisDivisor
NewTheorem Lagrange.eval_basisDivisor_right Lagrange.eval_basisDivisor_left_of_ne
