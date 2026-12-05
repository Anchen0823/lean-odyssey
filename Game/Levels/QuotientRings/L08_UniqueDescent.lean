import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 8
Title "挑战：商上的映射由代表元决定"
Introduction "两位工程师分别构造了商环上的环同态 f、g，并且已经核验它们对原环中每个代表元的取值一致。\n\n这是独立挑战。请证明 f 与 g 本身相等，不需要另加代表元的唯一性假设。"

Statement {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f g : R ⧸ I →+* S) (same : ∀ x : R, f (Ideal.Quotient.mk I x) = g (Ideal.Quotient.mk I x)) : f = g := by
  apply RingHom.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact same x

Conclusion "商映射是满射，每个商类至少有一个代表元。因而在所有代表元上取值一致足以证明两个环同态相等。"

/-- 每个商环元素都有一个原环中的代表元。 -/
TheoremDoc Ideal.Quotient.mk_surjective as "Ideal.Quotient.mk_surjective" in "环与商环"

/-- 两个环同态在所有输入处产生相同的像，就能推出同态相等。 -/
TheoremDoc RingHom.ext as "RingHom.ext" in "环与商环"
NewTheorem Ideal.Quotient.mk_surjective RingHom.ext
