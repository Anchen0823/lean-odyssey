import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 6
Title "恢复规则在像上唯一"
Introduction "若两个函数都能撤销同一编码，证明它们在任何合法编码上给出同一输入。\n\n相关练习：[固定点就是合法编码](../retractions/5)。"

Statement {α β : Type*} (f : α → β) (g h : β → α) (lg : LeftInverse g f) (lh : LeftInverse h f) (y : β) (hy : y ∈ Set.range f) : g y=h y := by
  Hint "从像成员条件中选取一个原像 x。输入 `obtain ⟨x,rfl⟩ := hy`。"
  Hint (hidden := true) "两个解码器都必须返回同一个 x。"
  obtain ⟨x,rfl⟩ := hy
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [lg,lh]`。"
  rw [lg,lh]

Conclusion "合法编码上的唯一性不依赖编码是否覆盖全部目标。"
