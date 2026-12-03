import Game.Levels.PartialMaps.L07_OneTraceOutput
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 9
Title "挑战：在成功域上验证双向恢复"
Introduction "编码和解码在每个成功输出上都能反向恢复。证明一个具体编码成功当且仅当相应解码成功，并证明同一编码字符不能来自两个不同输入。\n\n恢复律只约束成功的返回。结论还要说明一个成功编码对应的输入唯一。 需要回看相关练习时，可打开[同一输入不可能有两个成功终值](../partialmaps/7)。"

Statement {α β : Type*} (enc : α → Option β) (dec : β → Option α) (back : ∀ a b, enc a=some b → dec b=some a) (round : ∀ a b, dec b=some a → enc a=some b) : (∀ a b, enc a=some b ↔ dec b=some a) ∧ ∀ x y b, enc x=some b → enc y=some b → x=y := by
  constructor
  · exact fun a b => ⟨back a b,round a b⟩
  · intro x y b hx hy
    exact OdysseyPartial.unique dec b x y (back x b hx) (back y b hy)

Conclusion "部分编码的可逆性约束所有成功结果，同时允许输入或输出位于成功域之外。"
