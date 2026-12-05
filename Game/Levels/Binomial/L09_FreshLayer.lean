import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 9
Title "挑战：加入新元素后的大小层"
Introduction "在真实有限集合上检验帕斯卡分类，说明“新增”条件在哪里使用。\n\n比较插入前后的同一大小层。题面中特别给出了新元素原先不在集合内。 需要回看相关练习时，可打开[计算无序二元组数](../binomial/7)、[把逐点加法拆开求和](../bigops/5)。"

Statement (s : Finset ℕ) (x k : ℕ) (hx : x ∉ s) : ((insert x s).powersetCard (k+1)).card = (s.powersetCard k).card + (s.powersetCard (k+1)).card := by
  simp only [Finset.card_powersetCard, Finset.card_insert_of_notMem hx, Nat.choose_succ_succ']

Conclusion "新元素保证集合基数增加一，有无这个元素再决定落入哪一层。"
