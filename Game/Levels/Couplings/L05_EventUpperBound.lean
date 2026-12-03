import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 5
Title "单边事件误差"
Introduction "证明 X 进入 s 的概率至多为 Y 进入 s 的概率加两者的失配概率。\n\n相关练习：[交换两个观测](../couplings/4)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y := by
  Hint "在每个样本上比较三个贡献。输入 `unfold FiniteLaw.observe FiniteLaw.mismatch`。"
  Hint (hidden := true) "两者一致时左侧贡献可由右侧同一事件支付，失配时再由失配预算支付。"
  unfold FiniteLaw.observe FiniteLaw.mismatch
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← Finset.sum_add_distrib]`。"
  rw [← Finset.sum_add_distrib]
  Hint (strict := true) "这一步可用 `Finset.sum_le_sum`。逐项不等式可以在同一有限集上求和。输入 `apply Finset.sum_le_sum`。"
  apply Finset.sum_le_sum
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro i _`。"
  intro i _
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases e : X {i}=Y {i}`。"
  by_cases e : X i=Y i
  ·
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [{e}]`。"
    simp [e]
  ·
    Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases a : X {i} ∈ s <;> by_cases b : Y {i} ∈ s <;> simp [a,b,{e},P.nonneg {i}]`。"
    by_cases a : X i ∈ s <;> by_cases b : Y i ∈ s <;> simp [a,b,e,P.nonneg i]

Conclusion "这是从共享随机输入推导边缘事件误差的单边步骤。"

/-- 任意事件的单向概率差由失配概率控制。 -/
theorem OdysseyCoupling.upper {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y :=
  MyGame.Couplings.level5 P X Y s

/-- 任意事件的单向概率差由失配概率控制。 -/
TheoremDoc OdysseyCoupling.upper as "OdysseyCoupling.upper" in "有限概率与耦合"
NewTheorem OdysseyCoupling.upper
