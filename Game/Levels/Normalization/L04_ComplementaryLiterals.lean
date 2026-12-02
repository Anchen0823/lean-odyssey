import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 4
Title "互补文字无法同时满足"
Introduction "同一个编号的正、负文字组成一项合取，证明无论开关取何值它都不能为真。"

Statement (v : ℕ → Bool) (i : ℕ) : (Normal.both (.literal i false) (.literal i true)).eval v=false := by
  Hint "负文字和正文字读取的是同一个编号。"
  Hint (hidden := true) "展开范式的求值函数，再检查两种布尔值。"
  cases h : v i <;> simp [Normal.eval,h]

Conclusion "一个互补文字对足以使合取无法满足。"
