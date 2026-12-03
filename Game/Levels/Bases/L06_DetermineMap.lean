import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 6
Title "基向量决定线性映射"
Introduction "将两个映射在基上的一致性延伸到整个空间。\n\n相关练习：[所有坐标为零](../bases/5)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (f g : V →ₗ[K] V) (h : ∀ i, f (b i) = g (b i)) : f = g := by
  Hint "任一向量都可以按基展开，线性性把映射推过有限和。输入 `exact b.ext h`。"
  Hint (hidden := true) "b.ext 可以将基上逐项相等的条件直接用于线性映射。"
  exact b.ext h

Conclusion "检验两个线性映射相等时，只需比较它们在基上的值。"

/-- 在线性映射上，通过一组基的像判等。 -/
TheoremDoc Module.Basis.ext as "Module.Basis.ext" in "维数与投影"
NewTheorem Module.Basis.ext
