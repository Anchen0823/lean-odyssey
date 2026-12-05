import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 7
Title "比较两份候选分解"
Introduction "两位档案员独立提交了素因数列表 a、b。它们的排列可能不同，但所有元素都是素数，乘积也一致。\n\n不必逐项寻找匹配。将两份列表分别连接到同一个数的规范素因数列表，再通过排列关系的对称性与传递性连接它们。"

Statement (a b : List ℕ) (ha : ∀ p ∈ a, Nat.Prime p) (hb : ∀ p ∈ b, Nat.Prime p) (same : a.prod = b.prod) : List.Perm a b := by
  Hint "用 `Nat.primeFactorsList_unique` 将两份候选表分别连接到规范表。"
  Hint (hidden := true) "两条排列都指向规范表，因此第二条需用 `List.Perm.symm` 反向，再用 `List.Perm.trans` 拼接。"
  have left := Nat.primeFactorsList_unique same ha
  have right := Nat.primeFactorsList_unique (n := b.prod) rfl hb
  exact List.Perm.trans left (List.Perm.symm right)

Conclusion "素因数分解的唯一性不是要求列表顺序相同，而是要求每一种素数的重数一致。`List.Perm` 正好表达这项保证。"

/-- 把一个列表重排关系反向使用。 -/
TheoremDoc List.Perm.symm as "List.Perm.symm" in "素因数与整除"

/-- 将两次列表重排连接起来。 -/
TheoremDoc List.Perm.trans as "List.Perm.trans" in "素因数与整除"
NewTheorem List.Perm.symm List.Perm.trans
