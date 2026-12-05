import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 1
Title "读取第 i 个基向量的第 j 个坐标"
Introduction "高塔的不同楼层使用不同的坐标系。工程师给出一组有限基 b，并要求你读出其中第 i 个基向量在第 j 个方向上的坐标。\n\n`Module.Basis (Fin n) K V` 表示向量空间 V 上由 n 个下标索引的基，K 是标量域。`b i` 是基向量，`b.repr x j` 则是向量 x 在第 j 个方向上的系数。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (i j : Fin n) : b.repr (b i) j = if i = j then 1 else 0 := by
  Hint "比较 i 和 j 相等与不相等两种情况。寻找直接描述基向量坐标的定理。"
  Hint (hidden := true) "`exact b.repr_self_apply i j`。"
  exact b.repr_self_apply i j

Conclusion "每个基向量在自身位置的坐标为 1，在其他位置为 0。这条规则将抽象的基与熟悉的标准单位向量联系起来。"

/-- 一个基向量在自身编号的坐标为一，在其他位置为零。 -/
TheoremDoc Module.Basis.repr_self_apply as "Module.Basis.repr_self_apply" in "维数与投影"
NewTheorem Module.Basis.repr_self_apply

/-- 一组基将向量与有限支撑的坐标函数对应起来。 -/
DefinitionDoc Module.Basis as "Module.Basis" in "线性代数与矩阵"

/-- 取向量在给定基中的坐标表示。 -/
DefinitionDoc Module.Basis.repr as "Module.Basis.repr" in "线性代数与矩阵"
NewDefinition Module.Basis Module.Basis.repr
