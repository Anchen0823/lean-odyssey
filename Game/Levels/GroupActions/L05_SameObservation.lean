import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 5
Title "两个操作何时无法分辨"
Introduction "两位维修师分别对同一个机关状态 x 执行 a 和 b，得到相同的外观。档案员想知道这是否足以证明两个操作相同。\n\n一般来说并不够。将两个操作的差别写成相对操作 a⁻¹*b，就能判断差别是否恰好落在 x 的稳定子中。本关要建立观测相同与稳定子成员关系之间的双向等价。"

Statement {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x := by
  Hint "用 `change` 将稳定子成员条件写成 `(a⁻¹*b) • x=x`，再用 `rw [mul_smul]`。"
  Hint (hidden := true) "正向将 b • x 替换为 a • x，使用 `inv_smul_smul`；反向在等式两边作用 a，再用 `smul_inv_smul` 消去逆操作。"
  change a • x=b • x ↔ (a⁻¹*b) • x=x
  rw [mul_smul]
  constructor
  · intro same
    rw [← same,inv_smul_smul]
  · intro same
    calc
      a • x = a • (a⁻¹ • (b • x)) := congrArg (fun y : X => a • y) same.symm
      _ = b • x := smul_inv_smul _ _

Conclusion "两次观测相同，当且仅当它们的相对操作固定起点。稳定子不仅记录看不见的操作，还刻画了哪些操作在一次观测中无法区分。"

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
theorem OdysseyAction.collision {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x :=
  MyGame.GroupActions.level5 a b x

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
TheoremDoc OdysseyAction.collision as "OdysseyAction.collision" in "群作用与指数"

/-- 先施加逆操作再施加原操作会回到原点。 -/
TheoremDoc smul_inv_smul as "smul_inv_smul" in "群作用与指数"
NewTheorem OdysseyAction.collision smul_inv_smul
