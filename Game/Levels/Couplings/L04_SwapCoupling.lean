import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 4
Title "交换两个观测"
Introduction "证明同步输入下的失配概率对交换两个输出不敏感。\n\n相关练习：[同一个观测与自身比较](../couplings/3)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X := by
  Hint "相等关系是对称的。输入 `unfold FiniteLaw.mismatch`。"
  Hint (hidden := true) "仅须逐个样本交换比较方向。"
  unfold FiniteLaw.mismatch
  Hint (strict := true) "这一步可用 `Finset.sum_congr`。在相同的下标集上用逐项相等证明求和相等。输入 `apply Finset.sum_congr rfl`。"
  apply Finset.sum_congr rfl
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro i _`。"
  intro i _
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases same : X {i}=Y {i}`。"
  by_cases same : X i=Y i
  ·
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [{same}]`。"
    simp [same]
  ·
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [{same},Ne.symm {same}]`。"
    simp [same,Ne.symm same]

Conclusion "同一个失配量可以给两个方向上的误差提供预算。"

/-- 交换观测不改变失配概率。 -/
theorem OdysseyCoupling.swap {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X :=
  MyGame.Couplings.level4 P X Y

/-- 交换观测不改变失配概率。 -/
TheoremDoc OdysseyCoupling.swap as "OdysseyCoupling.swap" in "有限概率与耦合"
NewTheorem OdysseyCoupling.swap
