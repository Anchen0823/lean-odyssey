import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 1
Title "从核维数恢复秩"
Introduction "给定七维输入和二维核，求输出像的维数。\n\n相关练习：[从有限基读出维数](../bases/7)、[从零核推出单射](../linearmaps/7)。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (hv : finrank K V=7) (hk : finrank K (ker f)=2) : finrank K (range f)=5 := by
  Hint "秩和零化度相加，得到输入空间的维数。输入 `have count := f.finrank_range_add_finrank_ker`。"
  Hint (hidden := true) "像与核都是子空间，分别对它们取 finrank。"
  have count := f.finrank_range_add_finrank_ker
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "损失的自由度可以从像的维数中直接读出。"

/-- 像与核的维数和为定义域的维数。 -/
TheoremDoc LinearMap.finrank_range_add_finrank_ker as "LinearMap.finrank_range_add_finrank_ker" in "维数与投影"
NewTheorem LinearMap.finrank_range_add_finrank_ker

/-- 线性映射实际到达的向量所组成的子空间。 -/
DefinitionDoc LinearMap.range as "LinearMap.range" in "线性代数与矩阵"
NewDefinition LinearMap.range
