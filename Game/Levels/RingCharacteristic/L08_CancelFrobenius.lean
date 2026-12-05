import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 8
Title "挑战：从相等的素数幂恢复输入"
Introduction "维修师要确定素特征域中的取 p 次幂操作是否会混淆不同输入。\n\n这是独立挑战。已知 K 是特征 p 的域且 p 为素数，请证明两个元素的 p 次幂相等当且仅当原元素相等。"

Statement (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) : x^p=y^p ↔ x=y := by
  constructor
  · intro same
    apply frobenius_inj K p
    exact same
  · intro xy
    rw [xy]

Conclusion "在域中 Frobenius 映射单射，所以相等的输出能够恢复相等的输入。单射并不自动意味着任意域上的 Frobenius 都满射。"

/-- 在约化环上 Frobenius 映射是单射。 -/
TheoremDoc frobenius_inj as "frobenius_inj" in "环的特征与幂映射"
NewTheorem frobenius_inj
