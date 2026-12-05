import Game.Metadata
import Lean

World "Quantifiers"
Level 2
Title "排除所有见证"
Introduction "档案员想核对两种禁航条例是否等价：一条说不存在符合条件 P 的船，另一条说每艘船都不符合 P。\n\n左侧否定的是整个存在命题；右侧则对任意 x 给出否定。分别证明这两个方向，留意在哪里构造见证、在哪里拆开见证。"

Statement (α : Type) (P : α → Prop) : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  Hint "用 `constructor` 拆开 ↔。正向先假设不存在见证，再任选 x，假设 P x，构造一个被禁止的见证。"
  Hint (hidden := true) "若 hx : P x，`⟨x, hx⟩` 证明存在见证。反向则用 `rcases` 取出存在假设中的 x、hx，再用逐点否定得到 False。"
  constructor
  · intro hn x hx
    exact hn ⟨x, hx⟩
  · intro hall he
    rcases he with ⟨x, hx⟩
    exact hall x hx

Conclusion "两个方向都成立，因为任何一个符合条件的对象都会推翻不存在的说法。这是构造性逻辑中可以直接证明的量词否定关系。"
