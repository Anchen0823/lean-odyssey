import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 4
Title "一侧已被排除"
Introduction "巡桥人带来新消息：东桥已经封闭。既然至少有一座桥能通行，就只可能是西桥。\n\n把东桥可通行记作 P，西桥可通行记作 Q。`¬P` 表示 P 不成立，在 Lean 中就是 `P → False`。目标里的 `↔` 表示两个命题互相推出，需要证明两个方向。"

Statement (P Q : Prop) (hn : ¬ P) : (P ∨ Q) ↔ Q := by
  Hint "用 `constructor` 拆开 ↔。先从 P ∨ Q 推出 Q，再从 Q 推出 P ∨ Q。"
  constructor
  · intro h
    rcases h with hp | hq
    · Hint "这一支既假设 P 成立，又知道 P 不成立。输入 `exfalso`，把目标换成 False；证明矛盾即可结束这个分支。"
      exfalso
      Hint "¬P 是 P → False 的简写。{hn} 接受一份 P 的证明，而 {hp} 正是你需要的参数。`{hn} {hp}` 就是一份 False 的证明。"
      Hint (hidden := true) "输入 `exact {hn} {hp}`。"
      exact hn hp
    · Hint "这一支没有矛盾，但 {hq} 的类型正好就是 Q，可以直接使用。"
      exact hq
  · intro hq
    right
    exact hq

Conclusion "矛盾的一支被排除，另一支顺利通行。你学会了利用否定排除不可能的情况，也学会了分别证明充要条件的两个方向。"

NewTheorem False.elim

/-- 当前分支的假设互相矛盾时，输入 `exfalso` 将目标换成 False。接下来证明矛盾，便可结束这一分支。 -/
TacticDoc exfalso
NewTactic exfalso
