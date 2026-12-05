import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 8
Title "挑战：用大小分层计算全部子集"
Introduction "迷宫档案员将所有钥匙子集按大小分别存放，从大小 0 到 s.card。现在需要核验各层方案数的总和是否恰好等于整个幂集的大小。\n\n这是独立挑战，请证明题面中的有限求和等式。"

Statement (s : Finset ℕ) : (∑ k ∈ Finset.range (s.card+1), (s.powersetCard k).card) = s.powerset.card := by
  simp only [Finset.card_powersetCard, Finset.card_powerset, Nat.sum_range_choose]

Conclusion "每个子集恰好属于一个大小层。改写各层基数后，组合数的行和为 2 的 s.card 次幂，与幂集基数一致。"

/-- 杨辉三角第 n 行的总和等于 2 的 n 次幂。 -/
TheoremDoc Nat.sum_range_choose as "Nat.sum_range_choose" in "二项式计数"

/-- 一个 n 元有限集的幂集有 2 的 n 次方个成员。 -/
TheoremDoc Finset.card_powerset as "Finset.card_powerset" in "二项式计数"
NewTheorem Nat.sum_range_choose Finset.card_powerset
