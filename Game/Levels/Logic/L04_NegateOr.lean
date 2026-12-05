import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 4
Title "一侧已被排除"
Introduction "已知 P 不成立，也就是 ¬P。若 P 或 Q 至少有一个成立，只可能是哪一个？符号 ↔ 表示两个方向都要证明。\n\n这里首次用到 `exfalso`。它把当前分支的目标换成 False，让你用相互冲突的假设说明这个分支不可能发生。\n\n相关练习：[两条可能的路](../logic/3)。"

Statement (P Q : Prop) (hn : ¬ P) : (P ∨ Q) ↔ Q := by
  Hint "用 `constructor` 拆开 ↔。先从 P ∨ Q 推出 Q，再从 Q 推出 P ∨ Q。"
  constructor
  · Hint "第一个方向从 P ∨ Q 出发，输入 `intro h` 给这个前提起名。"
    intro h
    Hint "要从“或”推出 Q，必须分别处理两种可能。输入 `rcases {h} with hp | hq`，竖线两侧是你给这两个分支的假设起的名字。"
    rcases h with hp | hq
    · Hint "这一支同时假设 P 成立和 P 不成立，因此不可能发生。输入 `exfalso`，把当前目标换成 False。False 在 Lean 里表示矛盾。"
      exfalso
      Hint "¬P 是 P → False 的简写。{hn} 接受一份 P 的证明；你手里的 {hp} 就是。把两个名字用空格连起来，`{hn} {hp}` 就是一份 False 的证明。输入 `exact {hn} {hp}`。"
      Hint (hidden := true) "输入 `exact {hn} {hp}`，把这个矛盾交给 Lean。"
      exact hn hp
    · Hint "这一支给了你 {hq}，它正好证明目标 Q。"
      Hint (strict := true) (hidden := true) "输入 `exact {hq}`。"
      exact hq
  · Hint "正向证明完成了。反向从 Q 出发，用 `intro hq` 收下前提。"
    intro hq
    Hint "目标 P ∨ Q 的右边正是手中的 Q。输入 `right`，看看目标如何缩小。"
    right
    Hint (strict := true) "对照左栏与目标。`{hq}` 的类型正好是要交出的结论。输入 `exact {hq}`。"
    exact hq

Conclusion "反向只需选择右分支，正向用否定排除了左分支。"

NewTheorem False.elim

/-- 当前分支的假设互相矛盾时，输入 `exfalso` 将目标换成 False。接下来证明矛盾，便可结束这一分支。 -/
TacticDoc exfalso
NewTactic exfalso
