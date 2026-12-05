import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 5
Title "依条件事件划分总量"
Introduction "档案员要统计报警事件 a，并按设备是否故障 b 将记录分成两类：报警且故障、报警且未故障。\n\n先证明这两类互斥，再证明它们的并集恰好是 a。完成集合层面的划分后，才可使用互斥事件的概率加法公式。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) + P.mass (a ∩ bᶜ) = P.mass a := by
  Hint "用 `Finset.disjoint_left.mpr` 排除公共点；若一个点同时属于两块，它就既属于 b 又属于 bᶜ。"
  Hint (hidden := true) "用 `ext i; simp` 核验并集，再通过 `Finset.sum_union` 与 `congrArg P.mass` 连接概率等式。"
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

Conclusion "按 b 与其补集划分，既不会漏掉 a 中的任何结果，也不会重复计数。全概率公式建立在这项划分之上。"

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
