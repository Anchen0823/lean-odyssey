import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 7
Title "素数模数上的费马小定理"
Introduction "对不被素数 p 整除的底数，把欧拉周期写成 p-1。"

Statement (p a : ℕ) (hp : Nat.Prime p) (ha : ¬p ∣ a) : a^(p-1) ≡ 1 [MOD p] := by
  Hint "模数是素数时，只要底数不是其倍数。"
  Hint (hidden := true) "由 hp.coprime_iff_not_dvd 得到互素条件。"
  have cop := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ha)
  simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop

Conclusion "素数模数的欧拉函数等于 p-1。"

/-- 素数的欧拉函数值为该数减一。 -/
TheoremDoc Nat.totient_prime as "Nat.totient_prime" in "同余与模幂"
NewTheorem Nat.totient_prime
