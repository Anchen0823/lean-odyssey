import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 3
Title "换成较小的因数模数"
Introduction "从整除模数的条件出发，说明同余关系如何变弱。\n\n相关练习：[去掉模数的整倍数](../congruences/2)。"

Statement (d m a b : ℕ) (hd : d ∣ m) (h : a ≡ b [MOD m]) : a ≡ b [MOD d] := by
  Hint "差被 m 整除，而 d 又整除 m。输入 `exact Nat.ModEq.of_dvd hd h`。"
  Hint (hidden := true) "Nat.ModEq.of_dvd 的第一个参数是 hd，第二个参数是 h。"
  exact Nat.ModEq.of_dvd hd h

Conclusion "模数之间的整除方向决定可以保留多少信息。"

/-- 对模数的因数也保持同余。 -/
TheoremDoc Nat.ModEq.of_dvd as "Nat.ModEq.of_dvd" in "同余与模幂"
NewTheorem Nat.ModEq.of_dvd
