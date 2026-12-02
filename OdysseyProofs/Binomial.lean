import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

namespace OdysseyTest.Binomial

/-- 杨辉三角的两条边 -/
theorem boundaries (n : ℕ) : n.choose 0 = 1 ∧ n.choose n = 1 := by
  simp

/-- 无从选择的大小 -/
theorem outsideRow (n k : ℕ) (h : n < k) : n.choose k = 0 := by
  apply Nat.choose_eq_zero_of_lt
  omega

/-- 把新成员分进两种情况 -/
theorem pascal (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
  rfl

/-- 取补集得到对称项 -/
theorem complementSize (n k : ℕ) (hk : k ≤ n) : n.choose k = n.choose (n-k) := by
  exact Nat.choose_symm_of_eq_add (by omega)

/-- 用有限集合实现按大小计数 -/
theorem countSubsets (s : Finset ℕ) (k : ℕ) : (s.powersetCard k).card = s.card.choose k := by
  simp

/-- 双计数一个带标记的成员 -/
theorem markedMember (n k : ℕ) : n.choose (k+1) * (k+1) = n.choose k * (n-k) := by
  by_cases hk : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have step := Nat.add_one_mul_choose_eq (k+d) k
    rw [Nat.choose_succ_succ'] at step
    rw [Nat.add_sub_cancel_left]
    nlinarith only [step]
  · have outside : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt outside, Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    simp

/-- 计算无序二元组数 -/
theorem adjacentPairs (s : Finset ℕ) : (s.powersetCard 2).card = s.card * (s.card - 1) / 2 := by
  exact Eq.trans (Finset.card_powersetCard 2 s) (Nat.choose_two_right _)

/-- 挑战：用大小分层计算全部子集 -/
theorem rowTotal (s : Finset ℕ) : (∑ k ∈ Finset.range (s.card+1), (s.powersetCard k).card) = s.powerset.card := by
  rw [Finset.card_powerset]
  calc
    _ = ∑ k ∈ Finset.range (s.card+1), s.card.choose k := Finset.sum_congr rfl (fun k _ => Finset.card_powersetCard k s)
    _ = _ := Nat.sum_range_choose _

/-- 挑战：加入新元素后的大小层 -/
theorem freshLayer (s : Finset ℕ) (x k : ℕ) (hx : x ∉ s) : ((insert x s).powersetCard (k+1)).card = (s.powersetCard k).card + (s.powersetCard (k+1)).card := by
  repeat rw [Finset.card_powersetCard]
  rw [Finset.card_insert_of_notMem hx]
  rfl

end OdysseyTest.Binomial
