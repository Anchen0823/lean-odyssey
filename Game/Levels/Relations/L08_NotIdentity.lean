import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 8
Title "挑战：类相同就相等吗"
Introduction "档案整理完成，但管理员提出一个更强的声明：只要两个自然数属于同一个奇偶类，它们就是同一个数。\n\n这是本世界的独立挑战。请判断声明是否成立，并为 Lean 提供足够的证据。"

Statement : ¬ (∀ x y : Nat, x % 2 = y % 2 → x = y) := by
  intro claim
  have h := claim 0 2 rfl
  omega

Conclusion "0 与 2 的余数相同，但它们并不相等。分类可以保留运算规律，却丢失具体输入的信息；下一步研究商结构时，这个区别会更加重要。"
