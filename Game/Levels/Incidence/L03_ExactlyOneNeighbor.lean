import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 3
Title "对角关系的度数"
Introduction "两侧使用同一标签集，只允许两个标签相同的配对。\n\n相关练习：[全关联时的度数](../incidence/2)。"

Statement {α : Type*} [Fintype α] [DecidableEq α] (a : α) : degree (fun x y : α => y=x) a = 1 := by
  Hint "恰好有标签 a 可以满足这个条件。输入 `unfold degree`。"
  Hint (hidden := true) "将过滤结果识别为单点集。"
  unfold degree
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have single : Finset.univ.filter (fun y : α => y=a) = \{a} := by ext y; simp`。"
  have single : Finset.univ.filter (fun y : α => y=a) = {a} := by
    ext y
    simp
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{single}]`。"
  rw [single]
  Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
  simp

Conclusion "对角关系给出了左右标签之间的一一配对。"
