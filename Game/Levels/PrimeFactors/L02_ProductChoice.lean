import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 2
Title "素数从乘积追到一个因子"
Introduction "一批矿石的总量写成 a*b，档案员知道素数 p 整除总量，却已排除 p 整除 a 的可能。\n\n素数整除乘积时必整除至少一个因子。先将乘积的整除条件变成析取，再利用已知的否定排除其中一支。"

Statement (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a*b) (ha : ¬p ∣ a) : p ∣ b := by
  Hint "用 `hp.dvd_mul.mp h` 将乘积整除拆为 p ∣ a 或 p ∣ b。"
  Hint (hidden := true) "`.resolve_left ha` 使用左支的否定，保留右支的证明。"
  exact (hp.dvd_mul.mp h).resolve_left ha

Conclusion "素数的这个性质使因子能够沿乘积追踪。对于一般合数，整除乘积并不保证整除其中某个因子，例如 6 整除 2*3。"

/-- 素数整除乘积当且仅当它整除至少一个因子。 -/
TheoremDoc Nat.Prime.dvd_mul as "Nat.Prime.dvd_mul" in "素因数与整除"
NewTheorem Nat.Prime.dvd_mul
