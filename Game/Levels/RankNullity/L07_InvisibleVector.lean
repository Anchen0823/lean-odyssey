import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 7
Title "压缩产生不可见方向"
Introduction "装置的输出维数严格小于输入维数。维修师不满足于只知道信息会丢失，他要求交出一个非零的具体向量作为证据。\n\n先证明核不是底子空间，再利用非平凡子空间中存在非零元素的性质。核成员关系正是像等于零的条件。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ∃ v : V, v ≠ 0 ∧ f v=0 := by
  Hint "用 `LinearMap.ker_ne_bot_of_finrank_lt h` 取得 `ker f ≠ ⊥`。"
  Hint (hidden := true) "通过 `Submodule.exists_mem_ne_zero_of_ne_bot` 取出 v、成员证明和非零证明，再按目标顺序构造存在证据。"
  have nontrivial : ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨v,hv,hzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
  exact ⟨v,hzero,hv⟩

Conclusion "这个非零核向量是一个明确的不可见方向。将它加到任何输入上，线性映射的输出都不会变化。"

/-- 目标维数较小的线性映射把某个非零向量送到零。 -/
theorem OdysseyRank.invisible {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ∃ v : V, v ≠ 0 ∧ f v=0 :=
  MyGame.RankNullity.level7 f h

/-- 目标维数较小的线性映射把某个非零向量送到零。 -/
TheoremDoc OdysseyRank.invisible as "OdysseyRank.invisible" in "秩与零化度"

/-- 维数减少的线性映射，其核不是底子空间。 -/
TheoremDoc LinearMap.ker_ne_bot_of_finrank_lt as "LinearMap.ker_ne_bot_of_finrank_lt" in "秩与零化度"

/-- 非平凡子空间中存在非零向量。 -/
TheoremDoc Submodule.exists_mem_ne_zero_of_ne_bot as "Submodule.exists_mem_ne_zero_of_ne_bot" in "秩与零化度"
NewTheorem OdysseyRank.invisible LinearMap.ker_ne_bot_of_finrank_lt Submodule.exists_mem_ne_zero_of_ne_bot
