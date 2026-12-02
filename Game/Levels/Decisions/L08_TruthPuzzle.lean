import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 8
Title "挑战：三人的真假陈述"
Introduction "甲的陈述等价于乙为假，乙的陈述等价于甲和丙都为真。确定三人的真假。"

Statement (A B C : Prop) (hA : A ↔ ¬B) (hB : B ↔ A ∧ C) : A ∧ ¬B ∧ ¬C := by
  have nb : ¬B := fun b => hA.mp (hB.mp b).1 b
  have a := hA.mpr nb
  exact ⟨a, nb, fun c => nb (hB.mpr ⟨a,c⟩)⟩

Conclusion "局部假设乙为真立即自相矛盾，剩下两人的结论再由等价条件传播。"
