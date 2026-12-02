import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 8
Title "挑战：两个大指数的比较"
Introduction "两个指数模 k 同余，且 k 是给定底数的一个周期。证明两个幂的余数相等。"

Statement (a n k r s : ℕ) (h : a^k ≡ 1 [MOD n]) (hrs : r ≡ s [MOD k]) : a^r ≡ a^s [MOD n] := by
  have left := OdysseyPower.reduce a n k r h
  have right := OdysseyPower.reduce a n k s h
  change r%k = s%k at hrs
  rw [hrs] at left
  exact left.trans (Nat.ModEq.symm right)

Conclusion "模 k 比较指数与模 n 比较幂是两种不同的同余关系。"
