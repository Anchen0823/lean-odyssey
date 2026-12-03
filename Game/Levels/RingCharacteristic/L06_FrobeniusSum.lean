import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 6
Title "利用特征消去中间项"
Introduction "在特征为素数 p 的交换环中，展开三个元素之和的 p 次幂。\n\n相关练习：[从域结构排除合数特征](../ringcharacteristic/5)。"

Statement {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y z : R) : (x+y+z)^p=x^p+y^p+z^p := by
  Hint "先把 (x+y) 和 z 作为两个整体。输入 `rw [add_pow_char,add_pow_char]`。"
  Hint (hidden := true) "弗罗贝尼乌斯同态能把各次加法分开。"
  rw [add_pow_char,add_pow_char]

Conclusion "这一等式依赖环的特征，不能随意用于实数。"

/-- 在素特征交换环中取特征次幂与加法交换。 -/
TheoremDoc add_pow_char as "add_pow_char" in "环与商环"
NewTheorem add_pow_char
