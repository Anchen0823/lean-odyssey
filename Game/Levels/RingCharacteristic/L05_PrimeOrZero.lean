import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 5
Title "从域结构排除合数特征"
Introduction "域的特征 p 已知非零。证明它是一个素数。\n\n相关练习：[合成特征中的零因子](../ringcharacteristic/4)。"

Statement (K : Type*) [Field K] (p : ℕ) [CharP K p] (pos : p ≠ 0) : p.Prime := by
  Hint "在整环中，特征只能取素数或零。"
  Hint (hidden := true) "使用给定证据排除零的情形。 输入 `exact (CharP.char_is_prime_or_zero K p).resolve_right pos`。"
  exact (CharP.char_is_prime_or_zero K p).resolve_right pos

Conclusion "模六的现象不能在域中出现。"

/-- 整环的特征是素数或零。 -/
TheoremDoc CharP.char_is_prime_or_zero as "CharP.char_is_prime_or_zero" in "环与商环"
NewTheorem CharP.char_is_prime_or_zero
