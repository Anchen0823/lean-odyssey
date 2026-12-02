import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 6
Title "恢复规则在像上唯一"
Introduction "若两个函数都能撤销同一编码，证明它们在任何合法编码上给出同一输入。"

Statement {α β : Type*} (f : α → β) (g h : β → α) (lg : LeftInverse g f) (lh : LeftInverse h f) (y : β) (hy : y ∈ Set.range f) : g y=h y := by
  Hint "从像成员条件中选取一个原像 x。"
  Hint (hidden := true) "两个解码器都必须返回同一个 x。"
  obtain ⟨x,rfl⟩ := hy
  rw [lg,lh]

Conclusion "合法编码上的唯一性不依赖编码是否覆盖全部目标。"
