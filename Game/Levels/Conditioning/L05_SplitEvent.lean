import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 5
Title "依条件事件划分总量"
Introduction "按 b 是否发生将 a 分为两块，证明两块的概率之和等于原概率。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) + P.mass (a ∩ bᶜ) = P.mass a := by
  Hint "一个点要么属于 b，要么属于它的补集。"
  Hint (hidden := true) "先证两块互斥，再证明并集等于 a。"
  have dis : Disjoint (a∩b) (a∩bᶜ) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hj).2) (Finset.mem_inter.mp hi).2
  have parts : (a∩b) ∪ (a∩bᶜ) = a := by
    ext i
    simp
  calc
    P.mass (a∩b)+P.mass (a∩bᶜ) = P.mass ((a∩b)∪(a∩bᶜ)) := Eq.symm (Finset.sum_union dis)
    _ = P.mass a := congrArg P.mass parts

Conclusion "这个分解给出全概率公式的两个分支。"

/-- 以一个事件及其补集划分待计算的事件。 -/
theorem OdysseyCondition.split {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) + P.mass (a ∩ bᶜ) = P.mass a :=
  MyGame.Conditioning.level5 P a b

/-- 以一个事件及其补集划分待计算的事件。 -/
TheoremDoc OdysseyCondition.split as "OdysseyCondition.split" in "有限概率与耦合"

/-- 用不存在同时属于两边的点来证明有限集互斥。 -/
TheoremDoc Finset.disjoint_left as "Finset.disjoint_left" in "有限概率与耦合"

/-- 属于补事件等价于没有落入原事件。 -/
TheoremDoc Finset.mem_compl as "Finset.mem_compl" in "有限概率与耦合"

/-- 属于交事件等价于同时获得两边的成员证据。 -/
TheoremDoc Finset.mem_inter as "Finset.mem_inter" in "有限概率与耦合"
NewTheorem OdysseyCondition.split Finset.disjoint_left Finset.mem_compl Finset.mem_inter
