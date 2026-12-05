import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 8
Title "挑战：商上的映射由代表元决定"
Introduction "用商映射的满射性，从代表元上的约束推出商环上两个映射相等。\n\n已知两个映射在代表元上的行为；结论要求它们在整个商环上一致。 需要回看相关练习时，可打开[把环同态降到商环](../quotientrings/7)。"

Statement {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f g : R ⧸ I →+* S) (same : ∀ x : R, f (Ideal.Quotient.mk I x) = g (Ideal.Quotient.mk I x)) : f = g := by
  apply RingHom.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact same x

Conclusion "因为每个商类都有代表元，所有代表元上的取值决定了整个映射。"

/-- 每个商环元素都有一个原环中的代表元。 -/
TheoremDoc Ideal.Quotient.mk_surjective as "Ideal.Quotient.mk_surjective" in "环与商环"

/-- 两个环同态在所有输入处产生相同的像，就能推出同态相等。 -/
TheoremDoc RingHom.ext as "RingHom.ext" in "环与商环"
NewTheorem Ideal.Quotient.mk_surjective RingHom.ext
