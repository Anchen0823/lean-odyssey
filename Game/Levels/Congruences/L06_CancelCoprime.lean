import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 6
Title "在互素条件下恢复约分"
Introduction "把失败的约分命题补上互素条件，使用最大公约数判据完成证明。\n\n相关练习：[不能随意约去共同因子](../congruences/5)。"

Statement (m c a b : ℕ) (hc : m.Coprime c) (h : c * a ≡ c * b [MOD m]) : a ≡ b [MOD m] := by
  Hint "把 m.Coprime c 看作 m.gcd c = 1。输入 `exact Nat.ModEq.cancel_left_of_coprime hc h`。"
  Hint (hidden := true) "Nat.ModEq.cancel_left_of_coprime 可以接收 hc 和原来的同余式。"
  exact Nat.ModEq.cancel_left_of_coprime hc h

Conclusion "是否可以约分由因子与模数的最大公约数决定。"

/-- 与模数互素的因子可以从同余式两侧约去。 -/
TheoremDoc Nat.ModEq.cancel_left_of_coprime as "Nat.ModEq.cancel_left_of_coprime" in "同余与模幂"
NewTheorem Nat.ModEq.cancel_left_of_coprime
