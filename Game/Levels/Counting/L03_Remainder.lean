import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 3
Title "子集与剩余部分"
Introduction "较大的货物清单 t 中划出一份专供下一站的清单 s。管理员要核对预留部分与剩余部分相加是否正好等于总量。\n\n`s ⊆ t` 保证预留清单没有超出总清单；`t \\ s` 则是剩余的货物集合。两部分不相交，且共同覆盖 t。"

Statement (s t : Finset Nat) (h : s ⊆ t) : (t \ s).card + s.card = t.card := by
  Hint "子集假设 h 保证 t 可以拆成 s 与 t \\ s。寻找这一拆分对应的基数公式。"
  Hint (hidden := true) "用 `exact Finset.card_sdiff_add_card_eq_card h`。"
  exact Finset.card_sdiff_add_card_eq_card h

Conclusion "有限集合可以按不重叠的部分进行计数。证明总数等于各部分之和时，应先确认这些部分确实覆盖全体且没有重复。"

/-- 对于 s⊆t，将 t 分为 s 与 t\\s 两块。 -/
TheoremDoc Finset.card_sdiff_add_card_eq_card as "Finset.card_sdiff_add_card_eq_card" in "组合计数"
NewTheorem Finset.card_sdiff_add_card_eq_card
