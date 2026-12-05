import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 9
Title "挑战：排除多出一个方向的基"
Introduction "有人声称同一个空间在已有 n 个基方向之外，还能找到一组恰有 n + 1 个基向量的基。工程师要求独立核验这个声明。\n\n`Nonempty` 表示相应类型存在一个对象。请证明题面中那组更长的基不可能存在。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : ¬ Nonempty (Module.Basis (Fin (n+1)) K V) := by
  intro other
  obtain ⟨c⟩ := other
  have left : Module.finrank K V = n := by simpa using Module.finrank_eq_card_basis b
  have right : Module.finrank K V = n+1 := by simpa using Module.finrank_eq_card_basis c
  omega

Conclusion "两组有限基必须给出同一个 `Module.finrank K V`，否则维数将同时等于 n 和 n + 1。基可以更换，但维数不变。"
