import Lean

namespace OdysseyTest.Quantifiers

/-- 逆否推理 -/
theorem contra (P Q : Prop) (f : P → Q) : ¬ Q → ¬ P := by
  exact fun hn hp => hn (f hp)

/-- 排除所有见证 -/
theorem noWitness (α : Type) (P : α → Prop) : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  exact not_exists

/-- 一个反例足以推翻全称 -/
theorem counterexample (α : Type) (P : α → Prop) : (∃ x, ¬ P x) → ¬ (∀ x, P x) := by
  exact fun ⟨x, hn⟩ hall => hn (hall x)

/-- 全称量词与合取 -/
theorem allAnd (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun ⟨hp, hq⟩ x => ⟨hp x, hq x⟩⟩

/-- 存在量词与析取 -/
theorem existsOr (α : Type) (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  exact exists_or

/-- 与所有自然数相等的数 -/
theorem diagonal : ¬ ∃ n : Nat, ∀ m : Nat, n = m := by
  rintro ⟨n, hn⟩
  exact Nat.noConfusion (show (0 : Nat) = 1 from (hn 0).symm.trans (hn 1))

/-- 交换量词会怎样 -/
theorem order : (∀ x : Nat, ∃ y : Nat, y = x + 1) ∧ ¬ (∃ y : Nat, ∀ x : Nat, y = x + 1) := by
  constructor
  · exact fun x => ⟨x + 1, rfl⟩
  · rintro ⟨y, hy⟩
    have h₀ := hy 0
    have h₁ := hy 1
    omega

end OdysseyTest.Quantifiers
