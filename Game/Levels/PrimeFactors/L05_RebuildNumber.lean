import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 5
Title "从素因数表重建原数"
Introduction "档案员发现两批非零矿石有完全相同的素因数列表，想确认是否能据此恢复原编号。\n\n`List.prod` 将列表中的所有元素相乘。对列表等式两边应用同一个函数，再使用非零自然数的素因数乘积公式。"

Statement (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (lists : a.primeFactorsList = b.primeFactorsList) : a = b := by
  Hint "`congrArg List.prod lists` 将列表相等变成乘积相等。"
  Hint (hidden := true) "用 `simpa only [Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb] using products`，其中 products 是取得的乘积等式。"
  have products := congrArg List.prod lists
  simpa only [Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb] using products

Conclusion "非零自然数能由其素因数列表的乘积恢复。零与一的列表都为空，因此排除零是这项恢复保证的重要条件。"

/-- 非零自然数的素因数表乘积恢复原数。 -/
TheoremDoc Nat.prod_primeFactorsList as "Nat.prod_primeFactorsList" in "素因数与整除"
NewTheorem Nat.prod_primeFactorsList

/-- 把列表中的所有数相乘，空列表的乘积为一。 -/
DefinitionDoc List.prod as "List.prod" in "自然数与整除"
NewDefinition List.prod
