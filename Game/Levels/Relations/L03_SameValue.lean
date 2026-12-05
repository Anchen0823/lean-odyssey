import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 3
Title "由函数值划分类别"
Introduction "转运站有时会把不同起始编号送到同一个终点。档案员决定按函数值分类：两个输入 x、y 属于同一类，当且仅当 f x = f y。\n\n需要证明这条分类标准确实是一种等价关系。将自反、对称和传递三个要求分别展开，观察它们最终都是什么样的等式。"

Statement (f : Nat → Int) : Equivalence (fun x y => f x = f y) := by
  Hint "用 `constructor` 展开三个性质。分别引入所需的元素和关系假设。"
  Hint (hidden := true) "三个目标最终分别需要等式自反、对称和传递，可以使用 `rfl`、`Eq.symm`、`Eq.trans`。"
  constructor
  · intro x
    rfl
  · intro x y h
    exact Eq.symm h
  · intro x y z hxy hyz
    exact Eq.trans hxy hyz

Conclusion "输出相等会把输入划分成若干类，每一类对应一个实际出现的函数值。即使 f 不是单射，这种分类仍然满足等价关系的全部要求。"
