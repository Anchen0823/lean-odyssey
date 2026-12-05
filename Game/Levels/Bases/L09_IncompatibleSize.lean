import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 9
Title "挑战：排除多出一个方向的基"
Introduction "同一个空间已给出 n 个向量组成的基。证明不可能另有 n+1 个向量也组成基。\n\n两组基属于同一空间，题目要求排除长度多一的那一组。 需要回看相关练习时，可打开[从有限基读出维数](../bases/7)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : ¬ Nonempty (Module.Basis (Fin (n+1)) K V) := by
  intro other
  obtain ⟨c⟩ := other
  have left : Module.finrank K V = n := by simpa using Module.finrank_eq_card_basis b
  have right : Module.finrank K V = n+1 := by simpa using Module.finrank_eq_card_basis c
  omega

Conclusion "有限基可以更换，但更换基不能改变基向量数。"
