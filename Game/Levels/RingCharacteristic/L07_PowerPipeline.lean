import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 7
Title "多次使用素数幂"
Introduction "工程师将两轮素数幂处理串联：先取 p^n 次幂，再取 p^m 次幂。他希望用一次取幂代替两轮运算。\n\n这里要分清底数 x 的幂与自然数 p 的幂。先用幂的幂公式把两个指数相乘，再利用 p 的幂的乘积规律。"

Statement {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) (m n : ℕ) : (x^(p^n))^(p^m)=x^(p^(m+n)) := by
  Hint "用 `← pow_mul` 将嵌套幂改写成一个幂。"
  Hint (hidden := true) "再用 `pow_add` 与 `Nat.mul_comm (p^n) (p^m)` 对齐指数。"
  rw [← pow_mul,pow_add,Nat.mul_comm (p^n) (p^m)]

Conclusion "迭代次数的相加对应最终指数中的 p 的幂。题面这条组合等式本身来自幂运算规律，不必依赖素特征来证明。"
