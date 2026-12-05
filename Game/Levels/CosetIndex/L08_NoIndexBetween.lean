import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 8
Title "挑战：排除不相容的中间子群"
Introduction "档案室已有一个指数为 12 的子群 H，现计划增加一层包含 H 的子群 K，并要求 K 在 G 中的指数为 5。\n\n这是独立挑战。请证明这样的中间子群不存在，不需要知道环境群的具体乘法表。"

Statement {G : Type*} [Group G] (H : Subgroup G) (outer : H.index=12) : ¬ ∃ K : Subgroup G, H ≤ K ∧ K.index=5 := by
  rintro ⟨K,nest,idx⟩
  have divides := Subgroup.index_dvd_of_le nest
  rw [outer,idx] at divides
  omega

Conclusion "若 H≤K，K 的指数必须整除 H 的指数。但 5 不能整除 12，所以这种两级分类结构无法实现。"

/-- 上层子群的环境指数整除下层子群的指数。 -/
TheoremDoc Subgroup.index_dvd_of_le as "Subgroup.index_dvd_of_le" in "群作用与指数"
NewTheorem Subgroup.index_dvd_of_le
