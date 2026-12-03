import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 9
Title "挑战：合并两个互素模数的幂周期"
Introduction "底数与两个模数各自互素，两个模数也互素。证明两个欧拉周期的最小公倍数给出乘积模数上的周期。\n\n目标同时涉及两个周期和两个模数，检查最小公倍数位于指数的位置。 需要回看相关练习时，可打开[素数模数上的费马小定理](../modularpowers/7)。"

Statement (a m n : ℕ) (hmn : Nat.Coprime m n) (ham : Nat.Coprime a m) (han : Nat.Coprime a n) : a^(Nat.lcm (Nat.totient m) (Nat.totient n)) ≡ 1 [MOD m*n] := by
  have block (d e : ℕ) (hc : Nat.Coprime a d) (hd : Nat.totient d ∣ e) : a^e ≡ 1 [MOD d] := by
    obtain ⟨q,hq⟩ := hd
    rw [hq,pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow q
  apply (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp
  exact ⟨block m _ ham (Nat.dvd_lcm_left _ _), block n _ han (Nat.dvd_lcm_right _ _)⟩

Conclusion "共同周期在两个分量上都返回一，再由中国剩余原理合并。"

/-- 左输入整除最小公倍数。 -/
TheoremDoc Nat.dvd_lcm_left as "Nat.dvd_lcm_left" in "同余与模幂"

/-- 右输入整除最小公倍数。 -/
TheoremDoc Nat.dvd_lcm_right as "Nat.dvd_lcm_right" in "同余与模幂"
NewTheorem Nat.dvd_lcm_left Nat.dvd_lcm_right
