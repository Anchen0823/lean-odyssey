import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 3
Title "将指数平移一个周期"
Introduction "工程师已经找到一个能使 a^k 模 n 返回 1 的指数 k。现在计算任意次幂 a^r，想知道额外执行一轮是否会改变余数。\n\n指数加法对应幂的乘法。将 a^(r+k) 拆成 a^r 与 a^k 的乘积，再利用后一项的同余。"

Statement (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(r+k) ≡ a^r [MOD n] := by
  Hint "先用 `rw [pow_add]`。为 a^r 构造自反的同余，再与 h 相乘。"
  Hint (hidden := true) "试用 `simpa using (Nat.ModEq.refl (a^r)).mul h`。"
  rw [pow_add]
  simpa using (Nat.ModEq.refl (a^r)).mul h

Conclusion "给任意指数加上一轮周期，不会改变幂的余数。这就是利用周期缩短计算的依据。"

/-- 把两个指数的和展开为幂的乘积。 -/
TheoremDoc pow_add as "pow_add" in "同余与模幂"
NewTheorem pow_add
