import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 7
Title "比较两份候选分解"
Introduction "两份列表顺序可以不同。证明积相等且每项都是素数时，两表只差一个排列。\n\n相关练习：[具体分解中的重复因子](../primefactors/6)。"

Statement (a b : List ℕ) (ha : ∀ p ∈ a, Nat.Prime p) (hb : ∀ p ∈ b, Nat.Prime p) (same : a.prod = b.prod) : List.Perm a b := by
  Hint "将两张表都连接到同一个乘积的规范分解。输入 `have left := Nat.primeFactorsList_unique same ha`。"
  Hint (hidden := true) "List.Perm.trans 可以拼接两个重排，第二个重排需要反向。"
  have left := Nat.primeFactorsList_unique same ha
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have right := Nat.primeFactorsList_unique (n := b.prod) rfl hb`。"
  have right := Nat.primeFactorsList_unique (n := b.prod) rfl hb
  Hint (strict := true) "这一步可用 `List.Perm.trans`。将两次列表重排连接起来。"
  Hint (strict := true) (hidden := true) "输入 `exact List.Perm.trans {left} (List.Perm.symm {right})`。"
  exact List.Perm.trans left (List.Perm.symm right)

Conclusion "素因数分解的唯一性保留每种素数的重数，允许重排。"

/-- 把一个列表重排关系反向使用。 -/
TheoremDoc List.Perm.symm as "List.Perm.symm" in "素因数与整除"

/-- 将两次列表重排连接起来。 -/
TheoremDoc List.Perm.trans as "List.Perm.trans" in "素因数与整除"
NewTheorem List.Perm.symm List.Perm.trans
