import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 7
Title "压缩产生不可见方向"
Introduction "若目标空间比源空间维数低，构造一个非零输入，使它的像等于零。\n\n相关练习：[等维时由唯一解推到存在解](../ranknullity/6)。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ∃ v : V, v ≠ 0 ∧ f v=0 := by
  Hint "先从维数严格减少推出核不是底子空间。输入 `have nontrivial : ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h`。"
  Hint (hidden := true) "非平凡子空间中存在非零向量。"
  have nontrivial : ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨v,hv,hzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot {nontrivial}`。"
  obtain ⟨v,hv,hzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{v},{hzero},{hv}⟩`。"
  exact ⟨v,hzero,hv⟩

Conclusion "这个具体的见证可以加在任何信号上而不改变观测值。"

/-- 目标维数较小的线性映射把某个非零向量送到零。 -/
theorem OdysseyRank.invisible {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ∃ v : V, v ≠ 0 ∧ f v=0 :=
  MyGame.RankNullity.level7 f h

/-- 目标维数较小的线性映射把某个非零向量送到零。 -/
TheoremDoc OdysseyRank.invisible as "OdysseyRank.invisible" in "维数与投影"

/-- 维数减少的线性映射，其核不是底子空间。 -/
TheoremDoc LinearMap.ker_ne_bot_of_finrank_lt as "LinearMap.ker_ne_bot_of_finrank_lt" in "维数与投影"

/-- 非平凡子空间中存在非零向量。 -/
TheoremDoc Submodule.exists_mem_ne_zero_of_ne_bot as "Submodule.exists_mem_ne_zero_of_ne_bot" in "维数与投影"
NewTheorem OdysseyRank.invisible LinearMap.ker_ne_bot_of_finrank_lt Submodule.exists_mem_ne_zero_of_ne_bot
