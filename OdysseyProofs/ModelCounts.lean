import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

namespace OdysseyTest.ModelCounts

/-- 分步选择两个标签 -/
theorem independentLabels (m n : ℕ) : Fintype.card (Fin m × Fin n) = m*n := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

/-- 区分两类互斥的标签 -/
theorem taggedAlternatives (m n : ℕ) : Fintype.card (Fin m ⊕ Fin n)=m+n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

/-- 允许某一字段为空 -/
theorem optionalField (m n : ℕ) : Fintype.card (Option (Fin m) × Fin n) = m*n+n := by
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  ring

/-- 将字符串视作位置函数 -/
theorem finiteWords (k q : ℕ) : Fintype.card (Fin k → Fin q) = q^k := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

/-- 多加入一个二进制位 -/
theorem oneMoreBit (k : ℕ) : Fintype.card (Fin (k+1) → Bool) = 2*Fintype.card (Fin k → Bool) := by
  rw [Fintype.card_fun,Fintype.card_fun]
  simp [pow_succ,Nat.mul_comm]

/-- 删除一个指定编号 -/
theorem removeOneLabel (n : ℕ) (a : Fin (n+1)) : Fintype.card {i : Fin (n+1) // i ≠ a} = n := by
  have count := Fintype.card_subtype_compl (fun i : Fin (n+1) => i=a)
  simpa using count

/-- 第二步选择数依赖第一步 -/
theorem dependentChoices (n : ℕ) (size : Fin n → ℕ) : Fintype.card (Σ i : Fin n, Fin (size i)) = ∑ i, size i := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Fintype.card_fin _

/-- 挑战：有序且不重复的两个选择 -/
theorem differentLabels {α : Type*} (s : Finset α) : s.offDiag.card = s.card*(s.card-1) := by
  have h := Finset.offDiag_card s
  simpa only [Nat.mul_sub, Nat.mul_one] using h

/-- 挑战：最小无损编码容量 -/
theorem encodingCapacity (k : ℕ) : Nonempty ((Fin k → Bool) ≃ Fin (2^k)) ∧ ∀ m < 2^k, ¬ ∃ f : (Fin k → Bool) → Fin m, Function.Injective f := by
  have count : Fintype.card (Fin k → Bool) = 2^k := by simp
  refine ⟨⟨Fintype.equivFinOfCardEq count⟩,?_⟩
  intro m small encoding
  obtain ⟨f,hf⟩ := encoding
  have h := Fintype.card_le_of_injective f hf
  rw [count,Fintype.card_fin] at h
  exact (not_le_of_gt small) h

end OdysseyTest.ModelCounts
