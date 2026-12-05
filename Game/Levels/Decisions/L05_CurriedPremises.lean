import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 5
Title "在两个前提与一个合取间转换"
Introduction "登记员要求船员同时提交两份资格证明。旧系统依次接收 P、Q，新系统则一次接收一对证明。\n\n`P → Q → R` 是依次接收两个参数的函数；`(P ∧ Q) → R` 接收一个合取证据。试着将两种调用方式互相转换。"

Statement (P Q R : Prop) : (P → Q → R) ↔ ((P ∧ Q) → R) := by
  Hint "正向引入 f 和合取 h，然后将 h 的两个分量分别交给 f。"
  Hint (hidden := true) "反向引入 g、p、q，再用 `g ⟨p,q⟩` 提供成对的证据。"
  constructor
  · intro f h
    exact f h.1 h.2
  · intro g p q
    exact g ⟨p,q⟩

Conclusion "调整输入的分组并不改变规则能推出的结论。这种转换与程序设计中的柯里化和取消柯里化相对应。"
