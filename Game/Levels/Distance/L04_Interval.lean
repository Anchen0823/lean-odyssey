import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 4
Title "把误差区间移到中心"
Introduction "将误差界翻译为以 c 为中心的闭区间条件。\n\n相关练习：[把一个误差界拆成两个](../distance/3)。"

Statement (x c r : ℝ) : |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  Hint "abs_le 给出的是关于 x - c 的两个不等式。输入 `rw [abs_le]`。"
  Hint (hidden := true) "在两个方向分别取出 h.1 与 h.2，移项即可。"
  rw [abs_le]
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨by linarith [{h}.1], by linarith [{h}.2]⟩`。"
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨by linarith [{h}.1], by linarith [{h}.2]⟩`。"
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

Conclusion "平移保留顺序，中心只改变区间端点的位置。"
