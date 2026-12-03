import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 3
Title "一个样本的重建"
Introduction "只在一个节点采样，证明插值结果在任意位置 x 的值都等于该样本。\n\n相关练习：[有限表上的选择函数](../interpolation/2)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (v r : ι → F) (i : ι) (x : F) : (interpolate {i} v r).eval x=r i := by
  Hint "单点插值结果是常数多项式。输入 `rw [interpolate_singleton,eval_C]`。"
  Hint (hidden := true) "求值常数多项式会返回原常数。"
  rw [interpolate_singleton,eval_C]

Conclusion "一次观测足以重建常数模型。"

/-- 从有限采样表构造多项式的线性映射。 -/
DefinitionDoc Lagrange.interpolate as "Lagrange.interpolate" in "多项式与插值"

/-- 单节点插值产生常值多项式。 -/
TheoremDoc Lagrange.interpolate_singleton as "Lagrange.interpolate_singleton" in "插值"
NewDefinition Lagrange.interpolate
NewTheorem Lagrange.interpolate_singleton
