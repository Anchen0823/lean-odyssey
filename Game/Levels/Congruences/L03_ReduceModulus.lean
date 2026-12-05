import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 3
Title "换成较小的因数模数"
Introduction "一座周期为 m 的钟与另一座周期为 d 的钟同步，其中 d 整除 m。如果两个时刻在第一座钟上的读数相同，它们在第二座钟上也会相同吗？\n\n原来的同余提供模 m 的信息。因为 d ∣ m，这些信息足以推出模 d 的同余。"

Statement (d m a b : ℕ) (hd : d ∣ m) (h : a ≡ b [MOD m]) : a ≡ b [MOD d] := by
  Hint "`hd` 与 `h` 分别给出模数的整除关系和原同余式。寻找能组合二者的引理。"
  Hint (hidden := true) "`exact Nat.ModEq.of_dvd hd h`。"
  exact Nat.ModEq.of_dvd hd h

Conclusion "降到一个因数模数会保留同余关系，但通常丢失部分信息。注意整除方向是 d ∣ m，而不是 m ∣ d。"

/-- 对模数的因数也保持同余。 -/
TheoremDoc Nat.ModEq.of_dvd as "Nat.ModEq.of_dvd" in "同余与模幂"
NewTheorem Nat.ModEq.of_dvd
