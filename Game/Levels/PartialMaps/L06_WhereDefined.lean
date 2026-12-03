import Game.Levels.PartialMaps.L03_RecoverIntermediate
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 6
Title "恢复成功域的充要条件"
Introduction "证明二段计算有某个成功结果当且仅当第一段有一个使第二段也能继续的成功值。\n\n相关练习：[重新加括号不改变执行](../partialmaps/5)。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) : (∃ z, (f x).bind g=some z) ↔ ∃ y, f x=some y ∧ ∃ z, g y=some z := by
  Hint "先固定最终输出并拆开成功轨迹。输入 `constructor`。"
  Hint (hidden := true) "在两个存在量词之间重新排列取得的见证。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨z,ok⟩`。"
    rintro ⟨z,ok⟩
    Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨y,first,second⟩ := (OdysseyPartial.trace f g x {z}).mp {ok}`。"
    obtain ⟨y,first,second⟩ := (OdysseyPartial.trace f g x z).mp ok
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{y},{first},{z},{second}⟩`。"
    exact ⟨y,first,z,second⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨y,first,z,second⟩`。"
    rintro ⟨y,first,z,second⟩
    Hint (strict := true) "这一步可用 `OdysseyPartial.trace`。两段计算最终成功等价于存在成功的中间见证。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨{z},(OdysseyPartial.trace f g x {z}).mpr ⟨{y},{first},{second}⟩⟩`。"
    exact ⟨z,(OdysseyPartial.trace f g x z).mpr ⟨y,first,second⟩⟩

Conclusion "部分函数的成功域会随下一步需要的输入进一步收缩。"
