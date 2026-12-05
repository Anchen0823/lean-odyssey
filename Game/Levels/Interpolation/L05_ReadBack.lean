import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 5
Title "还原被采样的读数"
Introduction "绘图师已生成插值多项式，现在要抽查第 i 行读数是否正确。原始记录 h 说明 r i=a。\n\n`hi : i ∈ s` 保证这一行实际参与重建，而 distinct 保证各采样位置互不重合。先利用插值的节点求值性质，再代入具体读数。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (i : ι) (hi : i ∈ s) (a : F) (h : r i=a) : (interpolate s v r).eval (v i)=a := by
  Hint "使用 `eval_interpolate_at_node r distinct hi` 将插值在 v i 的值还原为 r i。"
  Hint (hidden := true) "`rw [eval_interpolate_at_node r distinct hi,h]`。"
  rw [eval_interpolate_at_node r distinct hi,h]

Conclusion "插值多项式在每个实际采样节点处恰好恢复原数据。它没有保证对未采样位置的读数也正确。"

/-- 在采样位置读回输入值。 -/
TheoremDoc Lagrange.eval_interpolate_at_node as "Lagrange.eval_interpolate_at_node" in "插值"
NewTheorem Lagrange.eval_interpolate_at_node
