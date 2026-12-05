import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 4
Title "投影重复执行保持不变"
Introduction "档案员要把任意编码空间中的记录 b 整理成合法编码：先 project，再 embed。工程师发现整理完一次后，再重复同一操作似乎不会改变结果。\n\n这里的幂等性是指 p(p b)=p b，而不是每个 b 本来就满足 p b=b。利用中间出现的解码再编码关系。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project (embed (project b)))=embed (project b) := by
  Hint "观察最里面被 embed 包住的输入，再找出可以用 recover 化简的那一段。"
  Hint (hidden := true) "用 `rw [recover]`。"
  rw [recover]

Conclusion "先解码再编码形成一个幂等映射。第一次可能改变记录，第二次不再改变，因为中间的 project(embed x) 可以恢复 x。"
