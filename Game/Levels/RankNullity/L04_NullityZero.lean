import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 4
Title "核维数为零保证可辨识"
Introduction "工程师已经测得某台装置的核维数为零，希望不用逐个比较输入就确认装置具有单射性。\n\n在有限维空间中，零维子空间恰好是只含零向量的底子空间 `⊥`。回想此前线性映射章节：核为底等价于映射单射。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (h : finrank K (ker f)=0) : Function.Injective f := by
  Hint "用 `apply LinearMap.ker_eq_bot.mp` 将单射目标改为核等于底子空间。"
  Hint (hidden := true) "`exact Submodule.finrank_eq_zero.mp h`。"
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp h

Conclusion "零化度为零意味着不存在任何非零不可见方向。有限维条件允许从维数证据恢复平凡核，进而证明单射。"

/-- 在有限维条件下，子空间维数为零当且仅当子空间为底。 -/
TheoremDoc Submodule.finrank_eq_zero as "Submodule.finrank_eq_zero" in "维数与投影"
NewTheorem Submodule.finrank_eq_zero
