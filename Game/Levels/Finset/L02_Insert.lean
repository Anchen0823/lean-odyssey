import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 2
Title "插入后怎样成为成员"
Introduction "新货物 a 到港了，管理员把它加入清单。原来登记过的货物 b 应当仍在新清单上，即使 a 和 b 恰好相同也无妨。\n\n`Finset.mem_insert` 将插入后的成员关系拆成「b = a 或 b 原本就在 s 中」。"

Statement (s : Finset ℕ) (a b : ℕ) (hb : b ∈ s) : b ∈ insert a s := by
  Hint "目标是插入后的成员关系。查看 `Finset.mem_insert.mpr` 接受什么条件；已有的 hb 能满足哪一项？"
  Hint (hidden := true) "`Or.inr hb` 证明 b = a ∨ b ∈ s，把它交给 `Finset.mem_insert.mpr`。"
  exact Finset.mem_insert.mpr (Or.inr hb)

Conclusion "新货物登记完成，旧记录没有丢失。`.mpr` 从等价式的右侧构造左侧的证明，`.mp` 则从左侧拆出右侧。"

NewTheorem Finset.mem_insert
