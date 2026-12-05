import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 9
Title "挑战：从小理想换到大理想"
Introduction "构造一个从第一个商到第二个商的环同态，证明它无需改变代表元。\n\n构造的对象是环同态，还要验证它在每个代表元上的取值。 需要回看相关练习时，可打开[把环同态降到商环](../quotientrings/7)。"

Statement {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) : ∃ f : R ⧸ I →+* R ⧸ J, ∀ x : R, f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  have vanishes : ∀ x ∈ I, Ideal.Quotient.mk J x = 0 := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)
  refine ⟨Ideal.Quotient.lift I (Ideal.Quotient.mk J) vanishes, ?_⟩
  intro x
  rfl

Conclusion "扩大理想后，更多代表元被识别；映射沿着理想包含的方向前进。"
