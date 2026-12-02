import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 3
Title "对角关系的度数"
Introduction "两侧使用同一标签集，只允许两个标签相同的配对。"

Statement {α : Type*} [Fintype α] [DecidableEq α] (a : α) : degree (fun x y : α => y=x) a = 1 := by
  Hint "恰好有标签 a 可以满足这个条件。"
  Hint (hidden := true) "将过滤结果识别为单点集。"
  unfold degree
  have single : Finset.univ.filter (fun y : α => y=a) = {a} := by
    ext y
    simp
  rw [single]
  simp

Conclusion "对角关系给出了左右标签之间的一一配对。"
