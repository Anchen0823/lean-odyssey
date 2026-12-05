import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 9
Title "挑战：合并两个互素模数的幂周期"
Introduction "两座计时钟分别按互素模数 m、n 运作，底数 a 与两个模数也都互素。调度员希望找到一个能同时适用的指数周期。\n\n这是本世界的独立综合挑战。请证明两个欧拉函数值的最小公倍数满足题面给出的乘积模数同余。"

Statement (a m n : ℕ) (hmn : Nat.Coprime m n) (ham : Nat.Coprime a m) (han : Nat.Coprime a n) : a^(Nat.lcm (Nat.totient m) (Nat.totient n)) ≡ 1 [MOD m*n] := by
  have block (d e : ℕ) (hc : Nat.Coprime a d) (hd : Nat.totient d ∣ e) : a^e ≡ 1 [MOD d] := by
    obtain ⟨q,hq⟩ := hd
    rw [hq,pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow q
  apply (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp
  exact ⟨block m _ ham (Nat.dvd_lcm_left _ _), block n _ han (Nat.dvd_lcm_right _ _)⟩

Conclusion "最小公倍数同时是两个欧拉周期的倍数，因此在两个模数下都返回 1。再利用互素模数上的同余合并定理，就能得到乘积模数的周期。"

/-- 左输入整除最小公倍数。 -/
TheoremDoc Nat.dvd_lcm_left as "Nat.dvd_lcm_left" in "同余与模幂"

/-- 右输入整除最小公倍数。 -/
TheoremDoc Nat.dvd_lcm_right as "Nat.dvd_lcm_right" in "同余与模幂"
NewTheorem Nat.dvd_lcm_left Nat.dvd_lcm_right
