import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 2
Title "两条关系指向同一端"
Introduction "先确定每条关系的方向，再从共同端点连接两个元素。\n\n相关练习：[每个元素与自身相关](../relations/1)。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y z : α) (hxy : R x y) (hzy : R z y) : R x z := by
  Hint "第二条关系的方向与要拼接的路径相反。"
  Hint (hidden := true) "用 Equivalence.symm 将 hzy 转向，再将 hxy 与它连接。 输入 `exact Equivalence.trans hR hxy (Equivalence.symm hR hzy)`。"
  exact Equivalence.trans hR hxy (Equivalence.symm hR hzy)

Conclusion "对称性允许反转其中一段，随后才能用传递性连接。"

/-- 将 R x y 的证据转成 R y x。 -/
TheoremDoc Equivalence.symm as "Equivalence.symm" in "函数与等价"
/-- 把 R x y 与 R y z 连接成 R x z。 -/
TheoremDoc Equivalence.trans as "Equivalence.trans" in "函数与等价"
NewTheorem Equivalence.symm Equivalence.trans
