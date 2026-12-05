import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 5
Title "从输出容量得到核的下界"
Introduction "高塔考虑用较低维的输出空间记录较高维的输入。工程师希望估计至少会有多少独立方向无法恢复。\n\n像是 W 的子空间，因此其维数不超过 W 的维数；再利用秩–零化度定理，就能给核维数建立下界。注意题面的维数之差是自然数减法。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) : finrank K V - finrank K W ≤ finrank K (ker f) := by
  Hint "取得 `(range f).finrank_le`，再取得 `f.finrank_range_add_finrank_ker`。"
  Hint (hidden := true) "将这两个事实交给 `omega`，处理自然数维数关系。"
  have cap := (range f).finrank_le
  have balance := f.finrank_range_add_finrank_ker
  omega

Conclusion "输出空间越小，核的维数至少越大。这个下界适用于任意满足题面条件的线性映射，不依赖具体矩阵。"

/-- 子空间维数不超过整个空间的维数。 -/
TheoremDoc Submodule.finrank_le as "Submodule.finrank_le" in "秩与零化度"
NewTheorem Submodule.finrank_le
