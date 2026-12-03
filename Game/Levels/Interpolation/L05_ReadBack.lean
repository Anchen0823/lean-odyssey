import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 5
Title "还原被采样的读数"
Introduction "采样表第 i 行的读数为 a。证明重建的多项式在对应节点的值为 a。\n\n相关练习：[先合并样本或先插值](../interpolation/4)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (i : ι) (hi : i ∈ s) (a : F) (h : r i=a) : (interpolate s v r).eval (v i)=a := by
  Hint "先把插值多项式在 v i 的值化为表中的第 i 项。输入 `rw [eval_interpolate_at_node r distinct hi,h]`。"
  Hint (hidden := true) "需要确认 i 确实是参与重建的节点。"
  rw [eval_interpolate_at_node r distinct hi,h]

Conclusion "重建在每个实际采样点上都能读回原数据。"

/-- 在采样位置读回输入值。 -/
TheoremDoc Lagrange.eval_interpolate_at_node as "Lagrange.eval_interpolate_at_node" in "插值"
NewTheorem Lagrange.eval_interpolate_at_node
