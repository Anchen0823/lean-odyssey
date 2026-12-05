import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 9
Title "挑战：加入新元素后的大小层"
Introduction "守门人最后在具体集合 s 中插入一枚原本不存在的钥匙 x，要求更新大小为 k + 1 的选择方案数。\n\n这是独立挑战。请根据实际集合的插入条件与题面给出的计数等式完成证明。"

Statement (s : Finset ℕ) (x k : ℕ) (hx : x ∉ s) : ((insert x s).powersetCard (k+1)).card = (s.powersetCard k).card + (s.powersetCard (k+1)).card := by
  simp only [Finset.card_powersetCard, Finset.card_insert_of_notMem hx, Nat.choose_succ_succ']

Conclusion "新元素使全集大小增加一。帕斯卡递推将新选择层分成包含 x 与不包含 x 两类，`hx` 正是保证新增确实发生的关键。"
