import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 8
Title "挑战：从相等的素数幂恢复输入"
Introduction "域 K 的特征为素数 p。证明两个元素的 p 次幂相等当且仅当这两个元素相等。"

Statement (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) : x^p=y^p ↔ x=y := by
  constructor
  · intro same
    apply frobenius_inj K p
    exact same
  · intro xy
    rw [xy]

Conclusion "域上的单射弗罗贝尼乌斯使取素数次幂的过程不会产生额外碰撞。"

/-- 在约化环上 Frobenius 映射是单射。 -/
TheoremDoc frobenius_inj as "frobenius_inj" in "环的特征与幂映射"
NewTheorem frobenius_inj
