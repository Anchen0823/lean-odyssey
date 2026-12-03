import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 5
Title "从素因数表重建原数"
Introduction "把相等的列表映到它们的乘积，解释为何要排除零。\n\n相关练习：[读出因数表的成员](../primefactors/4)。"

Statement (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (lists : a.primeFactorsList = b.primeFactorsList) : a = b := by
  Hint "取两边的 List.prod，然后把非零数的素因数乘积还原。输入 `have products := congrArg List.prod lists`。"
  Hint (hidden := true) "用 congrArg List.prod lists 取得乘积等式。"
  have products := congrArg List.prod lists
  Hint (strict := true) "这一步可用 `Nat.prod_primeFactorsList`。非零自然数的素因数表乘积恢复原数。输入 `simpa only [Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb] using {products}`。"
  simpa only [Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb] using products

Conclusion "0 和 1 的素因数表都为空，非零条件不能随意删去。"

/-- 非零自然数的素因数表乘积恢复原数。 -/
TheoremDoc Nat.prod_primeFactorsList as "Nat.prod_primeFactorsList" in "素因数与整除"
NewTheorem Nat.prod_primeFactorsList

/-- 把列表中的所有数相乘，空列表的乘积为一。 -/
DefinitionDoc List.prod as "List.prod" in "自然数与整除"
NewDefinition List.prod
