import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 5
Title "从输出容量得到核的下界"
Introduction "用输入和输出维数之差给出核维数的下界。\n\n相关练习：[核维数为零保证可辨识](../ranknullity/4)。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) : finrank K V - finrank K W ≤ finrank K (ker f) := by
  Hint "像空间包含在整个输出空间之内。输入 `have cap := (range f).finrank_le`。"
  Hint (hidden := true) "把秩至多等于输出维数代入总维数公式。"
  have cap := (range f).finrank_le
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have balance := f.finrank_range_add_finrank_ker`。"
  have balance := f.finrank_range_add_finrank_ker
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "输出维数不足时，至少有一个确定数量的自由度被消掉。"

/-- 子空间维数不超过整个空间的维数。 -/
TheoremDoc Submodule.finrank_le as "Submodule.finrank_le" in "维数与投影"
NewTheorem Submodule.finrank_le
