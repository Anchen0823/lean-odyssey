import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 8
Title "挑战：类相同就相等吗"
Introduction "独立构造反例，检验按奇偶分类能否恢复原来的自然数。"

Statement : ¬ (∀ x y : Nat, x % 2 = y % 2 → x = y) := by
  intro claim
  have h := claim 0 2 rfl
  omega

Conclusion "零和二拥有相同余数。分类可以保留运算结构，同时丢失输入信息。"
