import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 4
Title "一侧已被排除"
Introduction "已知 P 不成立，也就是 ¬P。若 P 或 Q 至少有一个成立，只可能是哪一个？符号 ↔ 表示两个方向都要证明。"

Statement (P Q : Prop) (hn : ¬ P) : (P ∨ Q) ↔ Q := by
  Hint "用 `constructor` 拆开 ↔。先从 P ∨ Q 推出 Q，再从 Q 推出 P ∨ Q。"
  constructor
  · intro h
    rcases h with hp | hq
    · Hint "这一支同时假设 P 成立和 P 不成立，因此不可能发生。输入 `exfalso`，把当前目标换成 False。False 在 Lean 里表示矛盾。"
      exfalso
      Hint "¬P 是 P → False 的简写。{hn} 接受一份 P 的证明；你手里的 {hp} 就是。把两个名字用空格连起来，`{hn} {hp}` 就是一份 False 的证明。"
      Hint (hidden := true) "输入 `exact {hn} {hp}`，把这个矛盾交给 Lean。"
      exact hn hp
    · Hint "这一支给了你 {hq}，它正好证明目标 Q。"
      exact hq
  · intro hq
    right
    exact hq

Conclusion "反向只需选择右分支，正向用否定排除了左分支。"

NewTheorem False.elim

/-- 当前分支的假设互相矛盾时，输入 `exfalso` 将目标换成 False。接下来证明矛盾，便可结束这一分支。 -/
TacticDoc exfalso
NewTactic exfalso
