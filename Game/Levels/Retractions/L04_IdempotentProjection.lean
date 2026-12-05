import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 4
Title "投影重复执行保持不变"
Introduction "在整个编码空间上先解码再编码，证明两次这样处理等于一次。\n\n相关练习：[叠加两层可恢复编码](../retractions/3)。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project (embed (project b)))=embed (project b) := by
  Hint "观察中间的 project (embed _)。输入 `rw [recover]`。"
  Hint (hidden := true) "它恰好能用恢复定律消去。"
  rw [recover]

Conclusion "先解码再编码给整个编码空间一个幂等投影。"
