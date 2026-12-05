import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 4
Title "互补文字无法同时满足"
Introduction "档案员在范式中发现同一个编号的两个互补文字：一个为正，一个为负。他希望确认它们的合取永远无法满足。\n\n这两个文字读取同一赋值，只是其中一个将真值取反。"

Statement (v : ℕ → Bool) (i : ℕ) : (Normal.both (.literal i false) (.literal i true)).eval v=false := by
  Hint "对 `v i` 分成 true 和 false 两种情况，再展开文字的求值。"
  Hint (hidden := true) "`cases h : v i <;> simp [Normal.eval,h]`。"
  cases h : v i <;> simp [Normal.eval,h]

Conclusion "互补文字构成不可满足的局部冲突。这为后面将蕴涵检查转化成不可满足性检查做好准备。"
