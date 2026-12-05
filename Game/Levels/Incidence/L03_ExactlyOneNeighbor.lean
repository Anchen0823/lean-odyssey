import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 3
Title "对角关系的度数"
Introduction "维修人员将左、右两侧使用相同编号，只允许小组 a 使用与自身标签相同的工位。\n\n固定 a 后，过滤条件 `y=a` 只允许一个右侧编号。先证明过滤结果就是单点集合，再计算其基数。"

Statement {α : Type*} [Fintype α] [DecidableEq α] (a : α) : degree (fun x y : α => y=x) a = 1 := by
  Hint "展开 `degree`，建立 `Finset.univ.filter (fun y : α => y=a) = {a}`。"
  Hint (hidden := true) "对集合等式用 `ext y; simp`，再将它代入度数目标并化简。"
  unfold degree
  have single : Finset.univ.filter (fun y : α => y=a) = {a} := by
    ext y
    simp
  rw [single]
  simp

Conclusion "对角关系将每个左侧对象恰好配给一个右侧对象，是一一对应的最简单关联模式。"
