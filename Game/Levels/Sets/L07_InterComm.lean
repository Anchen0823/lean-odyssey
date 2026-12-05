import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 7
Title "交换交集两边"
Introduction "通过逐元素等价证明两个集合相等。\n\n相关练习：[差集中的排除条件](../sets/6)。"

Statement (s t : Set ℕ) : s ∩ t = t ∩ s := by
  Hint "对元素使用 ext，然后交换合取的左右两项。输入 `ext x`。"
  Hint (hidden := true) "正、反向都可交换假设中的两个投影。"
  ext x
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{h}.2, {h}.1⟩`。"
    exact ⟨h.2, h.1⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{h}.2, {h}.1⟩`。"
    exact ⟨h.2, h.1⟩

Conclusion "谓词集合和有限集合都支持外延证明。"
