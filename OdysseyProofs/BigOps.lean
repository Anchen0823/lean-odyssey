import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace OdysseyTest.BigOps

/-- 没有项时的和 -/
theorem emptySum (f : Nat → Nat) : (∑ i ∈ (∅ : Finset Nat), f i) = 0 := by
  exact Finset.sum_empty

/-- 只有一项 -/
theorem single (f : Nat → Nat) (a : Nat) : (∑ i ∈ ({a} : Finset Nat), f i) = f a := by
  exact Finset.sum_singleton f a

/-- 插入新指标 -/
theorem insertTerm (s : Finset Nat) (a : Nat) (ha : a ∉ s) (f : Nat → Nat) : (∑ i ∈ insert a s, f i) = f a + ∑ i ∈ s, f i := by
  exact Finset.sum_insert ha

/-- 范围上界的下一项 -/
theorem range (f : Nat → Nat) (n : Nat) : (∑ i ∈ Finset.range (n + 1), f i) = (∑ i ∈ Finset.range n, f i) + f n := by
  rw [Finset.sum_range_succ]

/-- 把逐点加法拆开求和 -/
theorem twoSums (s : Finset Nat) (f g : Nat → Nat) : (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := by
  rw [Finset.sum_add_distrib]

/-- 没有因子时的积 -/
theorem emptyProd (f : Nat → Nat) : (∏ i ∈ (∅ : Finset Nat), f i) = 1 := by
  exact Finset.prod_empty

/-- 再乘上一个因子 -/
theorem rangeProd (f : Nat → Nat) (n : Nat) : (∏ i ∈ Finset.range (n + 1), f i) = (∏ i ∈ Finset.range n, f i) * f n := by
  rw [Finset.prod_range_succ]

/-- 前 n 个奇数的和 -/
theorem odds (n : Nat) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simpa only [Finset.sum_range_succ, ih] using (show k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 by ring)

end OdysseyTest.BigOps
