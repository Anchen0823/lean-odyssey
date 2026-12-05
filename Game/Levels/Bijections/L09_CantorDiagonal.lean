import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 9
Title "挑战：集合幂集不能被底集列尽"
Introduction "若 f 声称给底集的每个元素分配一个集合并列出所有集合，构造一个必定漏掉的集合。\n\n给定任意声称列出所有集合的函数，都应能证明其列举有遗漏。 需要回看相关练习时，可打开[单射给出与值域的等价](../bijections/7)。"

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

Conclusion "对角集合在编号 a 上有意与编号 a 所列的集合给出相反答案。"
