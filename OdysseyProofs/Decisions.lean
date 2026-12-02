import Mathlib.Logic.Function.Basic

namespace OdysseyTest.Decisions

/-- 从证据排除反证 -/
theorem doubleNegation (P : Prop) : P → ¬¬P := by
  exact fun p np => np p

/-- 消去三重否定 -/
theorem tripleNegation (P : Prop) : (¬¬¬P) ↔ ¬P := by
  exact ⟨fun h p => h (fun f => f p), fun f h => h f⟩

/-- 通过判定恢复证据 -/
theorem decidableNegation (P : Prop) [Decidable P] : ¬¬P → P := by
  intro nn
  match (inferInstance : Decidable P) with
  | isTrue p => exact p
  | isFalse np => exact False.elim (nn np)

/-- 按两种输入拆解规则 -/
theorem disjunctionElimination (P Q R : Prop) : ((P ∨ Q) → R) ↔ ((P → R) ∧ (Q → R)) := by
  constructor
  · intro f
    constructor
    · exact fun p => f (.inl p)
    · exact fun q => f (.inr q)
  · rintro ⟨f,g⟩ (p|q)
    · exact f p
    · exact g q

/-- 在两个前提与一个合取间转换 -/
theorem curriedPremises (P Q R : Prop) : (P → Q → R) ↔ ((P ∧ Q) → R) := by
  exact ⟨fun f h => f h.1 h.2, fun f p q => f ⟨p,q⟩⟩

/-- 由一个失败前提排除合取 -/
theorem rejectPair (P Q : Prop) : (¬P ∨ ¬Q) → ¬(P ∧ Q) := by
  exact fun h pq => h.elim (fun np => np pq.1) (fun nq => nq pq.2)

/-- 用一个可判定条件定位失败 -/
theorem decidableDeMorgan (P Q : Prop) [Decidable P] : ¬(P ∧ Q) → ¬P ∨ ¬Q := by
  intro h
  exact if p : P then Or.inr (fun q => h ⟨p,q⟩) else Or.inl p

/-- 挑战：三人的真假陈述 -/
theorem truthPuzzle (A B C : Prop) (hA : A ↔ ¬B) (hB : B ↔ A ∧ C) : A ∧ ¬B ∧ ¬C := by
  have bBad (b : B) : False := (hA.mp (hB.mp b).1) b
  refine ⟨hA.mpr bBad, bBad, ?_⟩
  intro c
  exact bBad (hB.mpr ⟨hA.mpr bBad,c⟩)

/-- 挑战：一个等价于排中律的原则 -/
theorem excludedMiddlePrinciple : (∀ P Q : Prop, (P → Q) → ¬P ∨ Q) ↔ (∀ P : Prop, P ∨ ¬P) := by
  constructor
  · intro h P
    exact (h P P id).elim Or.inr Or.inl
  · intro em P Q f
    exact (em P).elim (fun p => Or.inr (f p)) Or.inl

end OdysseyTest.Decisions
