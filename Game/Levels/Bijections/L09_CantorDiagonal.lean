import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 9
Title "挑战：集合幂集不能被底集列尽"
Introduction "旅馆的档案员声称，他能用类型 α 的每个元素作为编号，列出 α 的所有子集。若真能如此，函数 f : α → Set α 就应当是满射。\n\n这是独立综合挑战。请证明任意这样的函数都不可能覆盖所有子集。"

Statement {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro sur
  let D : Set α := {x | x ∉ f x}
  obtain ⟨a,ha⟩ := sur D
  have diagonalIff : a ∈ f a ↔ a ∉ f a := by
    calc
      a ∈ f a ↔ a ∈ D := by rw [ha]
      _ ↔ _ := by rfl
  have no : a ∉ f a := fun h => diagonalIff.mp h h
  exact no (diagonalIff.mpr no)

Conclusion "构造 D={x | x ∉ f x}。如果 D 被编号 a 列出，那么 a 是否属于 D 就恰好与 a 是否属于 f a 相反，产生矛盾。这是康托对角线论证。"
