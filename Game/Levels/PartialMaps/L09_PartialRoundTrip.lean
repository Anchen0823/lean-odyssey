import Game.Levels.PartialMaps.L07_OneTraceOutput
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 9
Title "挑战：在成功域上验证双向恢复"
Introduction "转运系统迎来双向编码验收。编码 enc 和解码 dec 都可能失败，但规格保证每次成功的编码都能被相应解码恢复，每次成功的解码也能反向编码。\n\n这是独立综合挑战。请证明具体成功编码与具体成功解码互为充要条件，并证明同一个成功编码不可能来自两个不同输入。"

Statement {α β : Type*} (enc : α → Option β) (dec : β → Option α) (back : ∀ a b, enc a=some b → dec b=some a) (round : ∀ a b, dec b=some a → enc a=some b) : (∀ a b, enc a=some b ↔ dec b=some a) ∧ ∀ x y b, enc x=some b → enc y=some b → x=y := by
  constructor
  · exact fun a b => ⟨back a b,round a b⟩
  · intro x y b hx hy
    exact OdysseyPartial.unique dec b x y (back x b hx) (back y b hy)

Conclusion "两条往返证书刻画了成功结果之间的双向对应，而确定的解码结果保证编码没有碰撞。这样的规格允许输入或输出位于成功域之外，不必假装每次调用都成功。"
