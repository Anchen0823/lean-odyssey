import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 3
Title "从满射恢复完整输出维数"
Introduction "另一台装置已被证明能够到达输出空间 W 中的每个向量，工程师需要确定它的像究竟覆盖多少维。\n\n`LinearMap.range_eq_top` 将满射性与像等于顶子空间联系起来。顶子空间包含整个 W，其维数就是 W 的维数。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : Function.Surjective f) : finrank K (range f)=finrank K W := by
  Hint "用 `LinearMap.range_eq_top.mpr h` 将像改写为顶子空间。"
  Hint (hidden := true) "输入 `rw [LinearMap.range_eq_top.mpr h]` 后，用 `simp` 化简维数。"
  rw [LinearMap.range_eq_top.mpr h]
  simp

Conclusion "满射意味着没有遗漏任何输出方向，因此像的维数等于整个目标空间的维数。"

/-- 满射当且仅当像空间等于整个目标空间。 -/
TheoremDoc LinearMap.range_eq_top as "LinearMap.range_eq_top" in "维数与投影"

/-- 顶子空间与环境空间具有相同有限维数。 -/
TheoremDoc finrank_top as "finrank_top" in "维数与投影"
NewTheorem LinearMap.range_eq_top finrank_top
