import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 2
Title "有限表上的选择函数"
Introduction "测量站扩大采样表，用 s 保存参与重建的有限编号，v 将编号映射到域 F 中的采样位置。\n\n`Set.InjOn v s` 保证 s 中不同编号对应不同位置。`Lagrange.basis s v i` 是第 i 个插值基多项式，应当只在自己的采样节点贡献 1，在其他节点贡献 0。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) : (Lagrange.basis s v i).eval (v j)=(if j=i then 1 else 0) := by
  Hint "用 `by_cases eqn : j=i`，分开相同节点和不同节点。"
  Hint (hidden := true) "相同节点 `subst j` 后用 `eval_basis_self distinct hi`；不同节点用 `eval_basis_of_ne (v:=v) (Ne.symm eqn) hj` 并化简。"
  by_cases eqn : j=i
  · subst j
    simpa using eval_basis_self distinct hi
  · simpa [eqn] using (eval_basis_of_ne (v:=v) (Ne.symm eqn) hj)

Conclusion "每个插值基多项式具有节点选择性。将它们分别乘以相应的读数再求和，就能让不同样本的贡献彼此分离。"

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
