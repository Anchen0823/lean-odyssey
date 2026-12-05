import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 8
Title "交并吸收"
Introduction "逐元素分析相交后保留下来的条件。\n\n相关练习：[交换交集两边](../sets/7)。"

Statement (s t : Set ℕ) : s ∩ (s ∪ t) = s := by
  Hint "正向读取第一项，反向额外构造并集的左分支。输入 `ext x`。"
  Hint (hidden := true) "反向先用 h 构造 Or.inl h，再与原条件 h 配对。"
  ext x
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "对照左栏与目标。`{h}.1` 的类型正好是要交出的结论。输入 `exact {h}.1`。"
    exact h.1
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "这一步可用 `Or.inl`。从 P 的证明构造 P ∨ Q。输入 `exact ⟨{h}, Or.inl {h}⟩`。"
    exact ⟨h, Or.inl h⟩

Conclusion "把集合代数还原成逻辑可以解释吸收律。"
