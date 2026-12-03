import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 6
Title "怎样判定同一个类"
Introduction "证明两个元素等价，当且仅当它们拥有相同的相关元素。\n\n相关练习：[沿函数拉回关系](../relations/5)。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y : α) : R x y ↔ ∀ z, R x z ↔ R y z := by
  Hint "正向使用对称和传递；反向把全称条件具体化到 y。输入 `constructor`。"
  Hint (hidden := true) "若 all y : R x y ↔ R y y，则从 hR.refl y 沿 .mpr 返回。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h z`。"
    intro h z
    Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
    constructor
    ·
      Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hx`。"
      intro hx
      Hint (strict := true) "从 `hR.trans` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
      Hint (strict := true) (hidden := true) "输入 `exact hR.trans (hR.symm {h}) {hx}`。"
      exact hR.trans (hR.symm h) hx
    ·
      Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hy`。"
      intro hy
      Hint (strict := true) "从 `hR.trans` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hR.trans {h} {hy}`。"
      exact hR.trans h hy
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro all`。"
    intro all
    Hint (strict := true) "这条等价式从右往左使用：先找到右边的证据，再用 .mpr 得到左边的目标。"
    Hint (strict := true) (hidden := true) "输入 `exact ({all} y).mpr (hR.refl y)`。"
    exact (all y).mpr (hR.refl y)

Conclusion "等价类相等可以逐点判断。反向只需把自反性代入一个合适的点。"
