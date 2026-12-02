import Mathlib.Data.Finset.Card

namespace OdysseyTest.Counting

/-- 新元素使基数增加一 -/
theorem insertFresh (s : Finset Nat) (a : Nat) (ha : a ∉ s) : (insert a s).card = s.card + 1 := by
  simp only [Finset.card_insert_eq_ite, if_neg ha]

/-- 删去一个已知成员 -/
theorem eraseOne (s : Finset Nat) (a : Nat) (ha : a ∈ s) : (s.erase a).card + 1 = s.card := by
  have h₁ := Finset.card_erase_of_mem ha
  have h₂ := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- 子集与剩余部分 -/
theorem remainder (s t : Finset Nat) (h : s ⊆ t) : (t \ s).card + s.card = t.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]
  have ht := Finset.card_le_card h
  omega

/-- 包含且同样大 -/
theorem equalSize (s t : Finset Nat) (hst : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  by_contra he
  have strict : s ⊂ t := ssubset_of_subset_of_ne hst he
  exact (Nat.not_lt_of_ge hcard) (Finset.card_lt_card strict)

/-- 两集合计数中的重复项 -/
theorem overlap (s t : Finset Nat) : (s ∪ t).card + (s ∩ t).card = s.card + t.card := by
  rw [Nat.add_comm (s ∪ t).card]
  exact Finset.card_inter_add_card_union s t

/-- 没有重复时直接相加 -/
theorem disjoint (s t : Finset Nat) (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := by
  have hi : s ∩ t = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
  simpa only [hi, Finset.card_empty, Nat.add_zero] using Finset.card_union_add_card_inter s t

/-- 映射什么时候保留个数 -/
theorem imageSize (s : Finset Nat) (f : Nat → Nat) : (s.image f).card ≤ s.card ∧ (Function.Injective f → (s.image f).card = s.card) := by
  exact ⟨Finset.card_image_le, fun hf => Finset.card_image_iff.mpr hf.injOn⟩

/-- 挑战：目标集合装不下 -/
theorem pigeonhole (s t : Finset Nat) (f : Nat → Nat) (inside : s.image f ⊆ t) (small : t.card < s.card) : ¬ Function.Injective f := by
  intro hf
  apply (Nat.not_le_of_lt small)
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injective s hf).symm
    _ ≤ t.card := Finset.card_le_card inside

end OdysseyTest.Counting
