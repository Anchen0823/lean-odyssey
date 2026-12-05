import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 4
Title "加上理想元素保持商类"
Introduction "档案记录 x 被加入了一项来自理想 I 的变化 t。档案员希望商环中的记录保持不变。\n\n商映射是环同态，因此保持加法。已知 ht : t ∈ I，可将 t 的像改写为零，再消去这个加数。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (x t : R) (ht : t ∈ I) : Ideal.Quotient.mk I (x+t) = Ideal.Quotient.mk I x := by
  Hint "先用 `map_add` 展开商映射，再从 ht 取得 t 的像等于零的证明。"
  Hint (hidden := true) "`rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero]`。"
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero]

Conclusion "理想中的变化对商类没有影响。不同代表元之所以能够表示同一商类，正是因为这些差异在商映射下变成零。"

/-- 一个环元素加零得到自身。 -/
TheoremDoc add_zero as "add_zero" in "环与商环"
NewTheorem add_zero
