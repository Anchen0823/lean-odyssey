import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 3
Title "由函数值划分类别"
Introduction "把输出相等看作输入之间的关系，逐项验证等价性。\n\n相关练习：[两条关系指向同一端](../relations/2)。"

Statement (f : Nat → Int) : Equivalence (fun x y => f x = f y) := by
  Hint "三项任务变成等式的自反、对称和传递。输入 `constructor`。"
  Hint (hidden := true) "用 constructor 后，以 rfl、Eq.symm、Eq.trans 处理三个目标。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
    intro x
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y h`。"
    intro x y h
    Hint (strict := true) "这一步可用 `Eq.symm`。将等式方向翻转。输入 `exact Eq.symm {h}`。"
    exact Eq.symm h
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x y z hxy hyz`。"
    intro x y z hxy hyz
    Hint (strict := true) "这一步可用 `Eq.trans`。将 {x} = {y} 与 {y} = {z} 串成 {x} = {z}。输入 `exact Eq.trans {hxy} {hyz}`。"
    exact Eq.trans hxy hyz

Conclusion "函数可以合并不同输入，输出值相同的输入构成一个类。"
