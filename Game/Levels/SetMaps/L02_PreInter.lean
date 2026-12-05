import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 2
Title "原像保交"
Introduction "把同一个函数值所满足的两个条件拆开。\n\n相关练习：[从输出端读原像](../setmaps/1)。"

Statement (f : Nat → Int) (s t : Set Int) : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by
  Hint "从一个任意输入 n 出发，两侧都要求 f n 同时属于 s 和 t。输入 `ext n`。"
  Hint (hidden := true) "先用 ext n 把集合等式化为逐点等价；成员假设 h 的 h.1 和 h.2 分别给出两个条件。"
  ext n
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{h}.1, {h}.2⟩`。"
    exact ⟨h.1, h.2⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{h}.1, {h}.2⟩`。"
    exact ⟨h.1, h.2⟩

Conclusion "同一点的两个条件可以逐项拉回。"
