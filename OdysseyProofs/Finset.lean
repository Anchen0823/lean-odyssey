import Mathlib.Data.Finset.Basic

namespace OdysseyTest.Finset

/-- 集合里的一个数 -/
theorem member (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : a ∈ s := by
  assumption

/-- 插入后怎样成为成员 -/
theorem afterInsert (s : Finset ℕ) (a b : ℕ) (hb : b ∈ s) : b ∈ insert a s := by
  simp [hb]

/-- 拆开删除后的成员条件 -/
theorem eraseMember (s : Finset ℕ) (a b : ℕ) (h : b ∈ s.erase a) : b ≠ a ∧ b ∈ s := by
  simpa using h

/-- 被删除的元素 -/
theorem eraseSelf (s : Finset ℕ) (a : ℕ) : a ∉ s.erase a := by
  simp

/-- 另一个成员的去留 -/
theorem eraseOther (s : Finset ℕ) (a b : ℕ) (hne : b ≠ a) : b ∈ s.erase a ↔ b ∈ s := by
  simp [hne]

/-- 删除之后再放回 -/
theorem restore (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : insert a (s.erase a) = s := by
  exact Finset.insert_erase ha

end OdysseyTest.Finset
