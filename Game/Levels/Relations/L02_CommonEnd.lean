import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 2
Title "两条关系指向同一端"
Introduction "档案中已有两份记录：x 与 y 等价，z 也与 y 等价。管理员希望确定 x 与 z 的关系。\n\n要使用传递性，必须先让两段关系的中间元素首尾相接。观察 hxy 与 hzy 的方向，必要时使用对称性反转其中一段。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y z : α) (hxy : R x y) (hzy : R z y) : R x z := by
  Hint "hxy 从 x 指向 y，而 hzy 从 z 指向 y。要将它们拼起来，第二段应改成什么方向？"
  Hint (hidden := true) "`Equivalence.symm hR hzy` 得到 R y z，再用 `Equivalence.trans hR hxy` 接上这份证明。"
  exact Equivalence.trans hR hxy (Equivalence.symm hR hzy)

Conclusion "对称性允许调转关系的方向，传递性允许连接关系。就像处理等式链一样，先检查每段的起点和终点，再进行组合。"

/-- 将 R x y 的证据转成 R y x。 -/
TheoremDoc Equivalence.symm as "Equivalence.symm" in "函数与等价"
/-- 把 R x y 与 R y z 连接成 R x z。 -/
TheoremDoc Equivalence.trans as "Equivalence.trans" in "函数与等价"
NewTheorem Equivalence.symm Equivalence.trans
