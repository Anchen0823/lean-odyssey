import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 1
Title "枚举一个素数的正因数"
Introduction "矿洞的档案员开始整理不能再分解成两个大于 1 的自然数的矿石编号，也就是素数。\n\n`Nat.Prime p` 表示 p 是素数。给定 d ∣ p，要证明 d 只有 1 和 p 两种可能。注意整除证明本身并不指定是哪一种。"

Statement (p d : ℕ) (hp : Nat.Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  Hint "`Nat.dvd_prime hp` 给出素数的因数刻画。当前已知的是等价式的哪一边？"
  Hint (hidden := true) "用 `(Nat.dvd_prime hp).mp hd` 从整除证明取得析取。"
  exact (Nat.dvd_prime hp).mp hd

Conclusion "素数的正因数只有 1 与自身。以后若已知一个因数不是 1，就能将这个析取进一步缩小为确定的等式。"

/-- 素数的自然数因数只有 1 和自身。 -/
TheoremDoc Nat.dvd_prime as "Nat.dvd_prime" in "素因数与整除"
NewTheorem Nat.dvd_prime

/-- 自然数为素数表示它至少为二，只有一和自身作为正因数。 -/
DefinitionDoc Nat.Prime as "Nat.Prime" in "自然数与整除"
NewDefinition Nat.Prime
