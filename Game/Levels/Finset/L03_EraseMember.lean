import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 3
Title "拆开删除后的成员条件"
Introduction "出港前，货物 a 被撤回。清单上仍有编号 b。管理员要确认两件事：b 不是 a，而且它原本就属于清单。\n\n`Finset.mem_erase` 将删除后的成员关系和这两个条件联系起来。与上一关相比，已知条件和目标的方向变了。"

Statement (s : Finset ℕ) (a b : ℕ) (h : b ∈ s.erase a) : b ≠ a ∧ b ∈ s := by
  Hint "已知的是删除后的成员关系，目标是合取。选用 `Finset.mem_erase` 从左到右的方向。"
  Hint (hidden := true) "`Finset.mem_erase.mp h` 的类型正好是目标，可以用 `exact`。"
  exact Finset.mem_erase.mp h

Conclusion "你取出了两份证据：b 与 a 不同，而且 b 原来就是成员。下一关将利用第一份证据排查错误记录。"

NewTheorem Finset.mem_erase
