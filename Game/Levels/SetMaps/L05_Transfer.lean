import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 5
Title "把包含关系移到另一侧"
Introduction "在直接像和逆像之间转移子集问题。\n\n相关练习：[给像集成员一个来源](../setmaps/4)。"

Statement (f : Nat → Int) (s : Set Nat) (t : Set Int) : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  Hint "正向给包含假设提供一个像集见证；反向打开已有的见证。输入 `constructor`。"
  Hint (hidden := true) "反向使用 rcases 将像集成员拆成输入、成员条件与等式。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h x hx`。"
    intro h x hx
    Hint (strict := true) "从 `{h}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
    Hint (strict := true) (hidden := true) "输入 `exact {h} ⟨{x}, {hx}, rfl⟩`。"
    exact h ⟨x, hx, rfl⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h y hy`。"
    intro h y hy
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {hy} with ⟨x, hx, rfl⟩`。"
    rcases hy with ⟨x, hx, rfl⟩
    Hint (strict := true) "从 `{h}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {h} {hx}`。"
    exact h hx

Conclusion "正向负责包装输入，反向负责拆开输出的来源。"
