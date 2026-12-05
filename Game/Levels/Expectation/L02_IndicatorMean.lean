import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 2
Title "指示函数的期望"
Introduction "调度员为一次运输设置奖励：如果结果属于成功事件 s，就获得 1；否则获得 0。这个随机变量称为事件的指示函数。\n\n期望的求和中，不属于 s 的样本贡献为零，属于 s 的样本贡献恰好等于自身的概率权重。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mean (fun x => if x ∈ s then 1 else 0) = P.mass s := by
  Hint "展开 mean 与 mass，利用 `mul_ite` 将每项分为事件内与事件外两种情况。"
  Hint (hidden := true) "尝试 `simp [FiniteLaw.mean, FiniteLaw.mass, mul_ite, Finset.sum_ite_mem]`。"
  simp [FiniteLaw.mean, FiniteLaw.mass, mul_ite, Finset.sum_ite_mem]

Conclusion "指示函数的期望等于事件概率。以后可以将事件发生次数写成若干指示变量的和，再利用期望的线性性计算平均次数。"

/-- 把左乘分配到两种条件分支。 -/
TheoremDoc mul_ite as "mul_ite" in "期望与协方差"

/-- 按成员条件置零的有限和等于在交集上求和。 -/
TheoremDoc Finset.sum_ite_mem as "Finset.sum_ite_mem" in "期望与协方差"
NewTheorem mul_ite Finset.sum_ite_mem
