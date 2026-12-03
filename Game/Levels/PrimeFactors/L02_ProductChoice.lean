import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 2
Title "素数从乘积追到一个因子"
Introduction "用素数整除乘积所得的析取与排除条件锁定一个因子。\n\n相关练习：[枚举一个素数的正因数](../primefactors/1)。"

Statement (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a*b) (ha : ¬p ∣ a) : p ∣ b := by
  Hint "先取得 p 整除 a 或 b，再去掉左侧。输入 `exact (hp.dvd_mul.mp h).resolve_left ha`。"
  Hint (hidden := true) "用 hp.dvd_mul.mp h 得到析取，再应用 resolve_left。"
  exact (hp.dvd_mul.mp h).resolve_left ha

Conclusion "合数不能普遍这样拆分乘积的整除性。"

/-- 素数整除乘积当且仅当它整除至少一个因子。 -/
TheoremDoc Nat.Prime.dvd_mul as "Nat.Prime.dvd_mul" in "素因数与整除"
NewTheorem Nat.Prime.dvd_mul
