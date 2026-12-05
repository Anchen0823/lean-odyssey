import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 5
Title "固定点就是合法编码"
Introduction "证明 b 被先解码再编码保持，当且仅当 b 是某个输入的实际编码。\n\n相关练习：[投影重复执行保持不变](../retractions/4)。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project b)=b ↔ b ∈ Set.range embed := by
  Hint "固定点等式直接给出一个原像。输入 `constructor`。"
  Hint (hidden := true) "反方向把 b 换成 embed x，再化简。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨project b,{h}⟩`。"
    exact ⟨project b,h⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨x,rfl⟩`。"
    rintro ⟨x,rfl⟩
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [recover]`。"
    rw [recover]

Conclusion "固定点条件可当作编码合法性检验。"
