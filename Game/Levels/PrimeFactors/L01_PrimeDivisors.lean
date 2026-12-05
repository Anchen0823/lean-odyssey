import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 1
Title "枚举一个素数的正因数"
Introduction "从 d 整除素数 p 的条件中分出两种可能，并留意 1 的特殊地位。\n\n相关练习：[互素只允许公因数一](../gcd/7)。"

Statement (p d : ℕ) (hp : Nat.Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  Hint "Nat.dvd_prime 将整除关系化为两个可能的等式。输入 `exact (Nat.dvd_prime hp).mp hd`。"
  Hint (hidden := true) "用 (Nat.dvd_prime hp).mp hd。"
  exact (Nat.dvd_prime hp).mp hd

Conclusion "要证明某个因数等于 p，只需再排除它等于 1。"

/-- 素数的自然数因数只有 1 和自身。 -/
TheoremDoc Nat.dvd_prime as "Nat.dvd_prime" in "素因数与整除"
NewTheorem Nat.dvd_prime

/-- 自然数为素数表示它至少为二，只有一和自身作为正因数。 -/
DefinitionDoc Nat.Prime as "Nat.Prime" in "自然数与整除"
NewDefinition Nat.Prime
