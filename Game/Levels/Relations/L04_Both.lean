import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 4
Title "同时满足两种等价关系"
Introduction "将两套分类标准取交集，检验得到的关系是否仍是等价关系。\n\n相关练习：[由函数值划分类别](../relations/3)。"

Statement (α : Type) (R S : α → α → Prop) (hr : Equivalence R) (hs : Equivalence S) : Equivalence (fun x y => R x y ∧ S x y) := by
  Hint "每个字段的目标是两项事实，用相应的原关系分别证明。输入 `constructor`。"
  Hint (hidden := true) "传递性中，两份合取的第一项走 R 路线，第二项走 S 路线。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
    intro x
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨hr.refl {x}, hs.refl {x}⟩`。"
    exact ⟨hr.refl x, hs.refl x⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y h`。"
    intro x y h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨hr.symm {h}.1, hs.symm {h}.2⟩`。"
    exact ⟨hr.symm h.1, hs.symm h.2⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y z h k`。"
    intro x y z h k
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨hr.trans {h}.1 {k}.1, hs.trans {h}.2 {k}.2⟩`。"
    exact ⟨hr.trans h.1 k.1, hs.trans h.2 k.2⟩

Conclusion "同时满足两种标准会把等价类细分。"
