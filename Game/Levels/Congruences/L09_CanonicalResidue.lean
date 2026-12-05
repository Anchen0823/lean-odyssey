import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 9
Title "挑战：规定区间里的唯一解"
Introduction "说明在互素模数的乘积范围内，两条余数信息足以唯一识别一个自然数。\n\n两份余数相同给的是同余信息，结论要求两个自然数本身相等。 需要回看相关练习时，可打开[两条余数约束的必要条件](../congruences/7)。"

Statement (m n x y : ℕ) (co : m.Coprime n) (hx : x < m * n) (hy : y < m * n) (hm : x ≡ y [MOD m]) (hn : x ≡ y [MOD n]) : x = y := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨hm, hn⟩
  exact h.eq_of_lt_of_lt hx hy

Conclusion "两个模数合成一个乘积模数；范围条件把同余强化为相等。"

/-- 当两个模数互素时，两条同余共同刻画乘积模数上的同余。 -/
TheoremDoc Nat.modEq_and_modEq_iff_modEq_mul as "Nat.modEq_and_modEq_iff_modEq_mul" in "同余与模幂"
NewTheorem Nat.modEq_and_modEq_iff_modEq_mul
