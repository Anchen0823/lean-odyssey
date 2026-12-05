import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 6
Title "在互素条件下恢复约分"
Introduction "上一次约分失败后，工程师为规则补上了一个条件：要约去的因子 c 必须与模数 m 互素。\n\n已知 `hc : m.Coprime c` 与 `h : c * a ≡ c * b [MOD m]`。这次可调用专门的互素消去定理，恢复原代表元的同余。"

Statement (m c a b : ℕ) (hc : m.Coprime c) (h : c * a ≡ c * b [MOD m]) : a ≡ b [MOD m] := by
  Hint "检查 `Nat.ModEq.cancel_left_of_coprime` 的两个前提是否都已具备。"
  Hint (hidden := true) "`exact Nat.ModEq.cancel_left_of_coprime hc h`。"
  exact Nat.ModEq.cancel_left_of_coprime hc h

Conclusion "与模数互素的因子可以从同余式两边消去。对于一般因子，不能直接套用普通等式的约分直觉。"

/-- 与模数互素的因子可以从同余式两侧约去。 -/
TheoremDoc Nat.ModEq.cancel_left_of_coprime as "Nat.ModEq.cancel_left_of_coprime" in "同余与模幂"
NewTheorem Nat.ModEq.cancel_left_of_coprime
