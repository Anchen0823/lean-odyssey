import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 7
Title "多次使用素数幂"
Introduction "证明逐次施加两轮素数幂映射，相当于一次按指数 p^(m+n) 取幂。\n\n相关练习：[利用特征消去中间项](../ringcharacteristic/6)。"

Statement {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) (m n : ℕ) : (x^(p^n))^(p^m)=x^(p^(m+n)) := by
  Hint "幂的幂相乘，p 的幂相乘则指数相加。输入 `rw [← pow_mul,pow_add,Nat.mul_comm (p^n) (p^m)]`。"
  Hint (hidden := true) "也可以直接读取迭代弗罗贝尼乌斯的合成定律。"
  rw [← pow_mul,pow_add,Nat.mul_comm (p^n) (p^m)]

Conclusion "每次施加素数幂，都会将已有的指数再乘 p。"
