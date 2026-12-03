import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 8
Title "挑战：排除不相容的中间子群"
Introduction "若 H 的指数为十二，证明不存在一个包含 H 且在环境群中指数为五的中间子群。"

Statement {G : Type*} [Group G] (H : Subgroup G) (outer : H.index=12) : ¬ ∃ K : Subgroup G, H ≤ K ∧ K.index=5 := by
  rintro ⟨K,nest,idx⟩
  have divides := Subgroup.index_dvd_of_le nest
  rw [outer,idx] at divides
  omega

Conclusion "指数五无法整除十二，因而无论群如何具体表示，这条子群链都不能出现。"

/-- 上层子群的环境指数整除下层子群的指数。 -/
TheoremDoc Subgroup.index_dvd_of_le as "Subgroup.index_dvd_of_le" in "群作用与指数"
NewTheorem Subgroup.index_dvd_of_le
