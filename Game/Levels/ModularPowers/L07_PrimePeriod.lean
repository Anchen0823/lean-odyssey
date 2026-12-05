import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 7
Title "素数模数上的费马小定理"
Introduction "对不被素数 p 整除的底数，把欧拉周期写成 p-1。\n\n相关练习：[用欧拉函数给出周期](../modularpowers/6)。"

Statement (p a : ℕ) (hp : Nat.Prime p) (ha : ¬p ∣ a) : a^(p-1) ≡ 1 [MOD p] := by
  Hint "模数是素数时，只要底数不是其倍数。输入 `have cop := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ha)`。"
  Hint (hidden := true) "由 hp.coprime_iff_not_dvd 得到互素条件。"
  have cop := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ha)
  Hint (strict := true) "这一步可用 `Nat.totient_prime`。素数的欧拉函数值为该数减一。输入 `simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient {cop}`。"
  simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop

Conclusion "素数模数的欧拉函数等于 p-1。"

/-- 素数的欧拉函数值为该数减一。 -/
TheoremDoc Nat.totient_prime as "Nat.totient_prime" in "同余与模幂"
NewTheorem Nat.totient_prime
