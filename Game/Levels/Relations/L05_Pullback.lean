import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 5
Title "沿函数拉回关系"
Introduction "档案员已经掌握输出类型 β 上的分类规则 R。为了给输入类型 α 分类，他不再直接比较 x、y，而是比较它们经过 f 后的结果。\n\n这种做法叫作沿函数拉回关系。新关系 `R (f x) (f y)` 的三个性质，都可以从原关系 hR 中获得。"

Statement (α β : Type) (f : α → β) (R : β → β → Prop) (hR : Equivalence R) : Equivalence (fun x y => R (f x) (f y)) := by
  Hint "依次证明三个性质，把新关系展开成对 f x、f y 等输出的关系。"
  Hint (hidden := true) "自反分支可用 `hR.refl (f x)`；其余两支分别应用 `hR.symm` 和 `hR.trans`。"
  constructor
  · intro x
    exact hR.refl (f x)
  · intro x y h
    exact hR.symm h
  · intro x y z h k
    exact hR.trans h k

Conclusion "前面按函数值相等分类，是取 R 为等号的特例。拉回任意等价关系都不需要 f 是单射或满射。"
