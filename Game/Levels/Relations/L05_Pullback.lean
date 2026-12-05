import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 5
Title "沿函数拉回关系"
Introduction "将输出空间的等价关系拉回输入空间。\n\n相关练习：[同时满足两种等价关系](../relations/4)。"

Statement (α β : Type) (f : α → β) (R : β → β → Prop) (hR : Equivalence R) : Equivalence (fun x y => R (f x) (f y)) := by
  Hint "要在 α 上比较 x 和 y，实际检验的是 β 上的 f x 与 f y。输入 `constructor`。"
  Hint (hidden := true) "hR.refl (f x) 已经是新关系在 x 处的自反证据。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
    intro x
    Hint (strict := true) "从 `hR.refl` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hR.refl (f {x})`。"
    exact hR.refl (f x)
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y h`。"
    intro x y h
    Hint (strict := true) "从 `hR.symm` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hR.symm {h}`。"
    exact hR.symm h
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y z h k`。"
    intro x y z h k
    Hint (strict := true) "从 `hR.trans` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hR.trans {h} {k}`。"
    exact hR.trans h k

Conclusion "输出相等的例子只是取 R 为等号的特例。"
