import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 9
Title "挑战：指标互素传到数值，但逆向呢"
Introduction "矿洞想用下标的整除关系预测斐波那契数之间的关系。档案员猜测：指标互素会传递到数值上，反过来也一定成立。\n\n这是独立综合挑战。题面要求先证明正向的普遍规律，再给出反向不成立的具体见证。"

Statement : (∀ m n, Nat.Coprime m n → Nat.Coprime (Nat.fib m) (Nat.fib n)) ∧ (∃ m n, ¬ Nat.Coprime m n ∧ Nat.Coprime (Nat.fib m) (Nat.fib n)) := by
  constructor
  · intro m n h
    change Nat.gcd (Nat.fib m) (Nat.fib n)=1
    rw [← Nat.fib_gcd, h.gcd_eq_one, Nat.fib_one]
  · exact ⟨2,2,by decide,by decide⟩

Conclusion "`Nat.fib_gcd` 将指标的最大公约数与数值的最大公约数连接起来。反向失败，是因为不同下标甚至可以映到同一个 1；题中 (2,2) 就是反例。"

/-- 指标取最大公约数与数列值取最大公约数相容。 -/
TheoremDoc Nat.fib_gcd as "Nat.fib_gcd" in "斐波那契"

/-- 一号项的值是一。 -/
TheoremDoc Nat.fib_one as "Nat.fib_one" in "斐波那契"
NewTheorem Nat.fib_gcd Nat.fib_one
