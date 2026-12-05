import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 5
Title "从域结构排除合数特征"
Introduction "神殿换用一个域 K。与一般环不同，域中每个非零元素都可逆，因此不允许两个非零元素的乘积为零。\n\n域的特征只能为素数或零。题面已给出 p≠0，请用这项条件排除零特征分支。"

Statement (K : Type*) [Field K] (p : ℕ) [CharP K p] (pos : p ≠ 0) : p.Prime := by
  Hint "`CharP.char_is_prime_or_zero K p` 给出一个析取。已有 pos 排除哪一支？"
  Hint (hidden := true) "`exact (CharP.char_is_prime_or_zero K p).resolve_right pos`。"
  exact (CharP.char_is_prime_or_zero K p).resolve_right pos

Conclusion "域的非零特征必须为素数。这里依赖的是域的代数结构，而不是关于任意环的结论。"

/-- 整环的特征是素数或零。 -/
TheoremDoc CharP.char_is_prime_or_zero as "CharP.char_is_prime_or_zero" in "环的特征与幂映射"
NewTheorem CharP.char_is_prime_or_zero
