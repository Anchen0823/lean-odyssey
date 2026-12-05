import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 8
Title "挑战：三人的真假陈述"
Introduction "档案室里有三条真假相互关联的记录：甲为真恰好意味着乙为假，乙为真恰好意味着甲和丙都为真。\n\n这是独立逻辑谜题。题面用 A、B、C 表示三条记录的真假，用 ↔ 表示它们之间的约束。请从这些约束证明指定的真假组合。"

Statement (A B C : Prop) (hA : A ↔ ¬B) (hB : B ↔ A ∧ C) : A ∧ ¬B ∧ ¬C := by
  have nb : ¬B := fun b => hA.mp (hB.mp b).1 b
  have a := hA.mpr nb
  exact ⟨a, nb, fun c => nb (hB.mpr ⟨a,c⟩)⟩

Conclusion "如果乙为真，它会迫使甲为真，而甲为真又意味着乙为假。排除乙之后，甲与丙的真假便可由两条等价关系逐步确定。"
