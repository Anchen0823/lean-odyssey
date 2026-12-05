import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 9
Title "挑战：从小理想换到大理想"
Introduction "档案系统准备扩大被忽略的差异范围，从理想 I 改为包含 I 的理想 J。工程师希望将旧商类转换成新商类。\n\n这是独立综合挑战。已知 hIJ : I ≤ J，请构造题面要求的环同态及其在所有代表元上的计算证明。"

Statement {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) : ∃ f : R ⧸ I →+* R ⧸ J, ∀ x : R, f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  have vanishes : ∀ x ∈ I, Ideal.Quotient.mk J x = 0 := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)
  refine ⟨Ideal.Quotient.lift I (Ideal.Quotient.mk J) vanishes, ?_⟩
  intro x
  rfl

Conclusion "I 中的元素在模 J 后也全部为零，因此从 R ⧸ I 到 R ⧸ J 的映射可以通过降映射构造。扩大理想意味着合并更多的代表元。"
