import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 2
Title "忽略零权重样本"
Introduction "两个观测在每个非零权重样本上相同。证明对任意输出事件，两份观测概率都相同。\n\n相关练习：[常值观测的事件概率](../couplings/1)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (h : ∀ i, P.weight i ≠ 0 → X i=Y i) (s : Finset α) : P.observe X s=P.observe Y s := by
  Hint "对每一项比较它对事件概率的贡献。输入 `apply Finset.sum_congr rfl`。"
  Hint (hidden := true) "权重为零使两种可能贡献都为零。"
  apply Finset.sum_congr rfl
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro i _`。"
  intro i _
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases zero : P.weight {i}=0`。"
  by_cases zero : P.weight i=0
  ·
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [{zero}]`。"
    simp [zero]
  ·
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [h {i} {zero}]`。"
    rw [h i zero]

Conclusion "等概率观测无需在零权重样本上逐点相同。"
