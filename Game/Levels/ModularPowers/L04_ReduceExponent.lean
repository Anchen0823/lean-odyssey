import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 4
Title "按余数拆分指数"
Introduction "档案员收到一个很大的指数 r，但通信站已经知道 a^k 模 n 等于 1。他希望只计算余数 r%k 对应的幂。\n\n`Nat.mod_add_div r k` 给出 r%k+k*(r/k)=r。将指数分成余数部分与完整周期部分，分别计算它们的同余。"

Statement (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^r ≡ a^(r%k) [MOD n] := by
  Hint "先证明 `a^(k*(r/k)) ≡ 1 [MOD n]`，利用周期的倍数仍然返回 1。"
  Hint (hidden := true) "用 `congrArg (fun j => a^j)` 将 `Nat.mod_add_div r k` 的反向等式传给幂，再以 `pow_add` 拆开两个指数部分。"
  have many : a^(k*(r/k)) ≡ 1 [MOD n] := by
    rw [pow_mul]
    simpa using h.pow (r/k)
  calc
    a^r = a^(r%k + k*(r/k)) := congrArg (fun j => a^j) (Eq.symm (Nat.mod_add_div r k))
    _ ≡ a^(r%k) [MOD n] := by
      rw [pow_add]
      simpa using (Nat.ModEq.refl (a^(r%k))).mul many

Conclusion "只需保留余数指数即可得到原幂的模 n 余数。这是大指数模运算中常见的降指数方法；计算时通常选一个正周期 k。"

/-- Reduce the exponent modulo a known period for this base and modulus. -/
theorem OdysseyPower.reduce (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^r ≡ a^(r%k) [MOD n] :=
  MyGame.ModularPowers.level4 a n k r h

/-- 按一个已知周期缩小指数，底数与模数保持原值。 -/
TheoremDoc OdysseyPower.reduce as "OdysseyPower.reduce" in "同余与模幂"

/-- 余数加上除数与商的乘积等于原数。 -/
TheoremDoc Nat.mod_add_div as "Nat.mod_add_div" in "同余与模幂"

/-- 自然数与自身同余。 -/
TheoremDoc Nat.ModEq.refl as "Nat.ModEq.refl" in "同余与模幂"

/-- 逐项相乘两个同余式。 -/
TheoremDoc Nat.ModEq.mul as "Nat.ModEq.mul" in "同余与模幂"
NewTheorem OdysseyPower.reduce Nat.mod_add_div Nat.ModEq.refl Nat.ModEq.mul
