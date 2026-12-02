import Mathlib.Data.Set.Basic

namespace OdysseyTest.Sets

/-- 集合由条件定义 -/
theorem membership (x : ℕ) (h : x < 4) : x ∈ ({n : ℕ | n < 4} : Set ℕ) := by
  change x < 4
  assumption

/-- 同时属于两个集合 -/
theorem intersection (s t : Set ℕ) (x : ℕ) (hs : x ∈ s) (ht : x ∈ t) : x ∈ s ∩ t := by
  constructor <;> assumption

/-- 把成员送入并集 -/
theorem union (s t : Set ℕ) (x : ℕ) (ht : x ∈ t) : x ∈ s ∪ t := by
  right
  exact ht

/-- 交集投影到右侧 -/
theorem subset (s t : Set ℕ) : s ∩ t ⊆ t := by
  exact Set.inter_subset_right

/-- 组合两次包含 -/
theorem trans (r s t : Set ℕ) (h₁ : r ⊆ s) (h₂ : s ⊆ t) : r ⊆ t := by
  exact h₁.trans h₂

/-- 差集中的排除条件 -/
theorem difference (s t : Set ℕ) (x : ℕ) (h : x ∈ s \ t) : x ∉ t := by
  intro ht
  exact h.2 ht

/-- 交换交集两边 -/
theorem interComm (s t : Set ℕ) : s ∩ t = t ∩ s := by
  exact Set.inter_comm s t

/-- 交并吸收 -/
theorem absorb (s t : Set ℕ) : s ∩ (s ∪ t) = s := by
  exact Set.Subset.antisymm Set.inter_subset_left (fun _ h => ⟨h, Or.inl h⟩)

end OdysseyTest.Sets
