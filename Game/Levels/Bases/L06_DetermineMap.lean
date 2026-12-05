import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 6
Title "基向量决定线性映射"
Introduction "两台线性装置 f、g 已通过全部基向量的对照测试。工程师想知道是否还需要检查其他向量，才能证明两台装置完全相同。\n\n任何向量都能由基向量线性组合得到，而线性映射保持这些组合。于是只比较在基上的取值，就足以判断整个映射。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (f g : V →ₗ[K] V) (h : ∀ i, f (b i) = g (b i)) : f = g := by
  Hint "目标是两个线性映射相等，已有 h 说明它们在基上逐项一致。寻找基上的外延性定理。"
  Hint (hidden := true) "`exact b.ext h`。"
  exact b.ext h

Conclusion "线性映射的全部信息可由其在一组基上的取值确定。这也是矩阵只需要保存有限列向量就能表示线性变换的原因。"

/-- 在线性映射上，通过一组基的像判等。 -/
TheoremDoc Module.Basis.ext as "Module.Basis.ext" in "维数与投影"
NewTheorem Module.Basis.ext
