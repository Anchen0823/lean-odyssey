import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 7
Title "素数模数上的费马小定理"
Introduction "当计时钟的模数 p 是素数时，欧拉函数具有特别简单的值。档案员想从欧拉定理推出费马小定理的一个形式。\n\n已知 p 不整除 a。利用素数的整除性质，将该条件变成 a 与 p 互素，再把 `Nat.totient p` 改成 p-1。"

Statement (p a : ℕ) (hp : Nat.Prime p) (ha : ¬p ∣ a) : a^(p-1) ≡ 1 [MOD p] := by
  Hint "`hp.coprime_iff_not_dvd.mpr ha` 给出的互素顺序与欧拉定理需要的顺序可能不同，检查是否要取对称性。"
  Hint (hidden := true) "令 `cop := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ha)`，再用 `simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop`。"
  have cop := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ha)
  simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop

Conclusion "素数 p 的欧拉函数为 p-1，所以不被 p 整除的底数，其 p-1 次幂模 p 等于 1。"

/-- 素数的欧拉函数值为该数减一。 -/
TheoremDoc Nat.totient_prime as "Nat.totient_prime" in "同余与模幂"
NewTheorem Nat.totient_prime
