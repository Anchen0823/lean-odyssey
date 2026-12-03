import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 9
Title "挑战：指标互素传到数值，但逆向呢"
Introduction "先从指标互素推出对应项互素，再给出两个不互素的指标，它们的数值仍互素。\n\n一项结论适用于任意互素指标；另一项要求给出具体反例，说明逆向推断可能失败。 需要回看相关练习时，可打开[倍增一步得到平方和](../fibonacci/7)。"

Statement : (∀ m n, Nat.Coprime m n → Nat.Coprime (Nat.fib m) (Nat.fib n)) ∧ (∃ m n, ¬ Nat.Coprime m n ∧ Nat.Coprime (Nat.fib m) (Nat.fib n)) := by
  constructor
  · intro m n h
    change Nat.gcd (Nat.fib m) (Nat.fib n)=1
    rw [← Nat.fib_gcd, h.gcd_eq_one, Nat.fib_one]
  · exact ⟨2,2,by decide,by decide⟩

Conclusion "数值映射保留互素性，但一和二都映到一，使逆向结论失效。"

/-- 指标取最大公约数与数列值取最大公约数相容。 -/
TheoremDoc Nat.fib_gcd as "Nat.fib_gcd" in "斐波那契"

/-- 一号项的值是一。 -/
TheoremDoc Nat.fib_one as "Nat.fib_one" in "斐波那契"
NewTheorem Nat.fib_gcd Nat.fib_one
