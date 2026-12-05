import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 3
Title "缩放一个基向量"
Introduction "维修师沿第 i 个基方向移动 c 倍单位位移，想核验坐标读数是否恰好是 c。\n\n`c • b i` 是标量与基向量的数乘。先利用坐标表示的线性性将 c 提到外面，再读取基向量在自身位置的坐标。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (c : K) (i : Fin n) : b.repr (c • b i) i = c := by
  Hint "使用 `map_smul` 处理数乘，再使用基向量自身的坐标公式。"
  Hint (hidden := true) "`simp [map_smul, b.repr_self]` 可以依次完成两个化简。"
  simp [map_smul, b.repr_self]

Conclusion "在指定基方向上的缩放系数可以直接从相应坐标恢复。这解释了基坐标为什么能够记录向量的线性组合。"

/-- 线性映射将数乘送到像的同一标量倍。 -/
TheoremDoc map_smul as "map_smul" in "维数与投影"
NewTheorem map_smul
