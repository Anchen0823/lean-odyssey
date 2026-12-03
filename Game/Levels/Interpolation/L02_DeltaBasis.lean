import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 2
Title "有限表上的选择函数"
Introduction "在指定的有限个不同节点上，验证第 i 个插值基函数恰好挑出自己的样本。\n\n相关练习：[设计两点开关](../interpolation/1)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) : (Lagrange.basis s v i).eval (v j)=(if j=i then 1 else 0) := by
  Hint "先分 j 是否为 i。输入 `by_cases eqn : j=i`。"
  Hint (hidden := true) "同一节点用 eval_basis_self，不同节点用 eval_basis_of_ne。"
  by_cases eqn : j=i
  ·
    Hint (strict := true) "用等式消去其中一个变量，检查剩下的式子。"
    Hint (strict := true) (hidden := true) "输入 `subst j`。"
    subst j
    Hint (strict := true) "Lean 会化简现有证据和目标，再比较两者；using 后放提供证据的那一项。输入 `simpa using eval_basis_self distinct hi`。"
    simpa using eval_basis_self distinct hi
  ·
    Hint (strict := true) "这一步可用 `Ne.symm`。交换不等证据所比较的两个对象。输入 `simpa [{eqn}] using (eval_basis_of_ne (v:=v) (Ne.symm {eqn}) hj)`。"
    simpa [eqn] using (eval_basis_of_ne (v:=v) (Ne.symm eqn) hj)

Conclusion "节点处的选择性让每个采样值有独立贡献。"

/-- 只在所选节点取一的拉格朗日基函数。 -/
DefinitionDoc Lagrange.basis as "Lagrange.basis" in "多项式与插值"

/-- 基函数在其所属节点取一。 -/
TheoremDoc Lagrange.eval_basis_self as "Lagrange.eval_basis_self" in "插值"

/-- 在另一个采样节点取零。 -/
TheoremDoc Lagrange.eval_basis_of_ne as "Lagrange.eval_basis_of_ne" in "插值"
NewDefinition Lagrange.basis

/-- 交换不等证据所比较的两个对象。 -/
TheoremDoc Ne.symm as "Ne.symm" in "插值"
NewTheorem Lagrange.eval_basis_self Lagrange.eval_basis_of_ne Ne.symm
