import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 5
Title "两个操作何时无法分辨"
Introduction "把 a 与 b 在 x 上的观测相同转化成相对操作属于 x 的稳定子。\n\n相关练习：[稳定状态的相对操作](../groupactions/4)。"

Statement {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x := by
  Hint "先把稳定子成员关系改写成不动点等式。输入 `change a • x=b • x ↔ (a⁻¹*b) • x=x`。"
  Hint (hidden := true) "可在等式两边同时作用 a 或它的逆。"
  change a • x=b • x ↔ (a⁻¹*b) • x=x
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [mul_smul]`。"
  rw [mul_smul]
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro same`。"
    intro same
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← {same},inv_smul_smul]`。"
    rw [← same,inv_smul_smul]
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro same`。"
    intro same
    Hint (strict := true) "沿等式链引入中间量。每一行右端是下一行左端，行末给出这一步成立的理由。"
    Hint (strict := true) (hidden := true) "这段等式链使用多行。在代码编辑模式中保留换行和缩进，输入：\n\n```lean\ncalc\n  a • x = a • (a⁻¹ • (b • x)) := congrArg (fun y : X => a • y) {same}.symm\n  _ = b • x := smul_inv_smul _ _\n```"
    calc
      a • x = a • (a⁻¹ • (b • x)) := congrArg (fun y : X => a • y) same.symm
      _ = b • x := smul_inv_smul _ _

Conclusion "一个观测的所有操作由稳定子控制。"

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
theorem OdysseyAction.collision {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x :=
  MyGame.GroupActions.level5 a b x

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
TheoremDoc OdysseyAction.collision as "OdysseyAction.collision" in "群作用与指数"

/-- 先施加逆操作再施加原操作会回到原点。 -/
TheoremDoc smul_inv_smul as "smul_inv_smul" in "群作用与指数"
NewTheorem OdysseyAction.collision smul_inv_smul
