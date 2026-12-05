import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 9
Title "挑战：规定区间里的唯一解"
Introduction "最后，调度员希望从两座互素周期的钟面读数恢复一个有限范围内的时刻。已知 x、y 都小于 m * n，并在两个模数下同余。\n\n这是独立挑战。证明这样的 x、y 必须相等。"

Statement (m n x y : ℕ) (co : m.Coprime n) (hx : x < m * n) (hy : y < m * n) (hm : x ≡ y [MOD m]) (hn : x ≡ y [MOD n]) : x = y := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨hm, hn⟩
  exact h.eq_of_lt_of_lt hx hy

Conclusion "互素条件使两条同余合成为模 m * n 的同余；而 x、y 都在标准代表元范围内，所以同余意味着相等。中国剩余定理的存在性和这里的唯一性共同解释了多周期编码。"

/-- 当两个模数互素时，两条同余共同刻画乘积模数上的同余。 -/
TheoremDoc Nat.modEq_and_modEq_iff_modEq_mul as "Nat.modEq_and_modEq_iff_modEq_mul" in "同余与模幂"
NewTheorem Nat.modEq_and_modEq_iff_modEq_mul
