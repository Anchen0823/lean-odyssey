import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 8
Title "挑战：用大小分层计算全部子集"
Introduction "每个子集落入唯一的大小层。把各层基数相加并与整个幂集比较。"

Statement (s : Finset ℕ) : (∑ k ∈ Finset.range (s.card+1), (s.powersetCard k).card) = s.powerset.card := by
  simp only [Finset.card_powersetCard, Finset.card_powerset, Nat.sum_range_choose]

Conclusion "对各个 k 的计数求和，得到每个元素选或不选的全部方案。"

/-- 杨辉三角第 n 行的总和等于 2 的 n 次幂。 -/
TheoremDoc Nat.sum_range_choose as "Nat.sum_range_choose" in "二项式计数"

/-- 一个 n 元有限集的幂集有 2 的 n 次方个成员。 -/
TheoremDoc Finset.card_powerset as "Finset.card_powerset" in "二项式计数"
NewTheorem Nat.sum_range_choose Finset.card_powerset
