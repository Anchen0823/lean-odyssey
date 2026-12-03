import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 3
Title "缩放一个基向量"
Introduction "追踪在单个基向量方向加入的系数，计算同一位置的最终坐标。\n\n相关练习：[坐标函数读取和向量](../bases/2)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (c : K) (i : Fin n) : b.repr (c • b i) i = c := by
  Hint "先提出标量，再使用基向量在自身位置的坐标。输入 `simp [map_smul, b.repr_self]`。"
  Hint (hidden := true) "b.repr_self 将基向量的坐标化成单点支撑函数。"
  simp [map_smul, b.repr_self]

Conclusion "坐标能恢复沿指定方向的缩放系数。"

/-- 线性映射将数乘送到像的同一标量倍。 -/
TheoremDoc map_smul as "map_smul" in "维数与投影"
NewTheorem map_smul
