import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 1
Title "从核维数恢复秩"
Introduction "线性代数高塔开始验收一台信息压缩装置。输入空间有七个独立方向，其中两个方向位于核中，也就是输入变化后输出完全不变的部分。\n\n`finrank K V` 表示有限维向量空间的维数；`ker f` 与 `range f` 分别是核与像。秩–零化度定理说明，像的维数与核的维数之和等于输入维数。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (hv : finrank K V=7) (hk : finrank K (ker f)=2) : finrank K (range f)=5 := by
  Hint "用 `have count := f.finrank_range_add_finrank_ker` 取得维数平衡等式。"
  Hint (hidden := true) "结合 hv、hk，使用 `omega` 计算像的维数。"
  have count := f.finrank_range_add_finrank_ker
  omega

Conclusion "输入的七个自由度中，有两个属于不可见的核，因此像有五维。秩–零化度定理将保留的信息与丢失的信息联系起来。"

/-- 像与核的维数和为定义域的维数。 -/
TheoremDoc LinearMap.finrank_range_add_finrank_ker as "LinearMap.finrank_range_add_finrank_ker" in "维数与投影"
NewTheorem LinearMap.finrank_range_add_finrank_ker

/-- 线性映射实际到达的向量所组成的子空间。 -/
DefinitionDoc LinearMap.range as "LinearMap.range" in "线性代数与矩阵"
NewDefinition LinearMap.range
