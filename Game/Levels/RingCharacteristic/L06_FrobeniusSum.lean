import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 6
Title "利用特征消去中间项"
Introduction "神殿的计算器运行在素特征 p 的交换环中，维修师发现 p 次幂可以直接分配到加法各项上。\n\n`[Fact p.Prime]` 是以类型类形式提供的素性证据。素特征下，中间二项式系数在环中消失，因此 `(x+y)^p=x^p+y^p`。对三项和应用两次这项规律。"

Statement {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y z : R) : (x+y+z)^p=x^p+y^p+z^p := by
  Hint "先将 x+y 视为一个整体，与 z 一起应用 `add_pow_char`。"
  Hint (hidden := true) "`rw [add_pow_char,add_pow_char]`。"
  rw [add_pow_char,add_pow_char]

Conclusion "Frobenius 幂映射保持加法，这是素特征带来的特殊结构。在实数等零特征环上，一般不能使用这样的幂分配公式。"

/-- 在素特征交换环中取特征次幂与加法交换。 -/
TheoremDoc add_pow_char as "add_pow_char" in "环的特征与幂映射"
NewTheorem add_pow_char
