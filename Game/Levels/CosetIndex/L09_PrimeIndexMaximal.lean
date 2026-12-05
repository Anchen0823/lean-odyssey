import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 9
Title "挑战：素数指数之间没有中间层"
Introduction "神殿最后需要核验一份分层设计：H 在 G 中的指数为素数 p，工程师想在 H 与 G 之间插入一个中间子群 K。\n\n这是独立综合挑战。题面只给出 H≤K 及素数指数条件，请证明 K 只能是 H 自身或整个群。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (p : ℕ) (prime : p.Prime) (idx : H.index=p) : K=⊤ ∨ K=H := by
  have divides := Subgroup.index_dvd_of_le nest
  rw [idx] at divides
  rcases (Nat.dvd_prime prime).mp divides with one | same
  · exact Or.inl (Subgroup.index_eq_one.mp one)
  · have count := Subgroup.relIndex_mul_index nest
    rw [idx,same] at count
    have relative : H.relIndex K=1 := (Nat.eq_of_mul_eq_mul_right prime.pos) (by simpa using count)
    exact Or.inr (le_antisymm (Subgroup.relIndex_eq_one.mp relative) nest)

Conclusion "中间子群 K 的指数必须整除素数 p，因此它只能为 1 或 p。指数为 1 时 K 是整个群；指数为 p 时 H 在 K 中的相对指数为 1，从而 H=K。这说明素数指数子群是极大真子群。"

/-- 指数等于一当且仅当子群等于整个群。 -/
TheoremDoc Subgroup.index_eq_one as "Subgroup.index_eq_one" in "群作用与指数"

/-- 相对指数为一当且仅当上层子群包含于下层子群。 -/
TheoremDoc Subgroup.relIndex_eq_one as "Subgroup.relIndex_eq_one" in "群作用与指数"

/-- 自然数等式可消去共同的正右因子。 -/
TheoremDoc Nat.eq_of_mul_eq_mul_right as "Nat.eq_of_mul_eq_mul_right" in "群作用与指数"

/-- 双向包含或双向小于等于给出相等。 -/
TheoremDoc le_antisymm as "le_antisymm" in "群作用与指数"
NewTheorem Subgroup.index_eq_one Subgroup.relIndex_eq_one Nat.eq_of_mul_eq_mul_right le_antisymm
