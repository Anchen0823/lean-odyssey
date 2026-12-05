import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 1
Title "读取第 i 个基向量的第 j 个坐标"
Introduction "从 repr 读出基向量的坐标函数，区分坐标位置相同与不同的情形。\n\n相关练习：[把矩阵解释成线性映射](../matrices/7)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (i j : Fin n) : b.repr (b i) j = if i = j then 1 else 0 := by
  Hint "基向量只有自己的位置为一。输入 `exact b.repr_self_apply i j`。"
  Hint (hidden := true) "使用 b.repr_self_apply i j。"
  exact b.repr_self_apply i j

Conclusion "这个坐标规律把抽象基向量与标准单位向量联系起来。"

/-- 一个基向量在自身编号的坐标为一，在其他位置为零。 -/
TheoremDoc Module.Basis.repr_self_apply as "Module.Basis.repr_self_apply" in "维数与投影"
NewTheorem Module.Basis.repr_self_apply

/-- 一组基将向量与有限支撑的坐标函数对应起来。 -/
DefinitionDoc Module.Basis as "Module.Basis" in "线性代数与矩阵"

/-- 取向量在给定基中的坐标表示。 -/
DefinitionDoc Module.Basis.repr as "Module.Basis.repr" in "线性代数与矩阵"
NewDefinition Module.Basis Module.Basis.repr
