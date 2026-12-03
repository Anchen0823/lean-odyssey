import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 9
Title "挑战：素数指数之间没有中间层"
Introduction "H 在 G 中的指数是素数，且 H ≤ K。证明中间子群 K 只能等于 H 或整个群。\n\n结论给出中间子群的两个端点可能性，需要排除严格居中的情况。 需要回看相关练习时，可打开[只有一个陪集会发生什么](../cosetindex/7)。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (p : ℕ) (prime : p.Prime) (idx : H.index=p) : K=⊤ ∨ K=H := by
  have divides := Subgroup.index_dvd_of_le nest
  rw [idx] at divides
  rcases (Nat.dvd_prime prime).mp divides with one | same
  · exact Or.inl (Subgroup.index_eq_one.mp one)
  · have count := Subgroup.relIndex_mul_index nest
    rw [idx,same] at count
    have relative : H.relIndex K=1 := (Nat.eq_of_mul_eq_mul_right prime.pos) (by simpa using count)
    exact Or.inr (le_antisymm (Subgroup.relIndex_eq_one.mp relative) nest)

Conclusion "指数为素数的子群是极大真子群。相对指数为一的证据把指数比较提升为实际的子群相等。"

/-- 指数等于一当且仅当子群等于整个群。 -/
TheoremDoc Subgroup.index_eq_one as "Subgroup.index_eq_one" in "群作用与指数"

/-- 相对指数为一当且仅当上层子群包含于下层子群。 -/
TheoremDoc Subgroup.relIndex_eq_one as "Subgroup.relIndex_eq_one" in "群作用与指数"

/-- 自然数等式可消去共同的正右因子。 -/
TheoremDoc Nat.eq_of_mul_eq_mul_right as "Nat.eq_of_mul_eq_mul_right" in "群作用与指数"

/-- 双向包含或双向小于等于给出相等。 -/
TheoremDoc le_antisymm as "le_antisymm" in "群作用与指数"
NewTheorem Subgroup.index_eq_one Subgroup.relIndex_eq_one Nat.eq_of_mul_eq_mul_right le_antisymm
