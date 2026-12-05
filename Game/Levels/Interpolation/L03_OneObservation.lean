import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 3
Title "一个样本的重建"
Introduction "绘图师只有一条采样记录 r i，希望先构造最简单的插值模型。\n\n参与重建的编号集合只有 i。单点插值生成常数多项式，所以不论在什么位置 x 求值，都应该得到这一条样本读数。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (v r : ι → F) (i : ι) (x : F) : (interpolate {i} v r).eval x=r i := by
  Hint "用 `interpolate_singleton` 将单点插值改写成常数多项式。"
  Hint (hidden := true) "`rw [interpolate_singleton,eval_C]`。"
  rw [interpolate_singleton,eval_C]

Conclusion "一个样本足以确定常数模型，但未必能确定次数更高的模型。后面将用次数约束精确刻画唯一性。"

/-- 从有限采样表构造多项式的线性映射。 -/
DefinitionDoc Lagrange.interpolate as "Lagrange.interpolate" in "多项式与插值"

/-- 单节点插值产生常值多项式。 -/
TheoremDoc Lagrange.interpolate_singleton as "Lagrange.interpolate_singleton" in "插值"
NewDefinition Lagrange.interpolate
NewTheorem Lagrange.interpolate_singleton
