import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 7
Title "相反数带来的反例"
Introduction "把相互整除的判等方法放到整数上，构造一族反例。\n\n相关练习：[自然数中的相互整除](../divisibility/6)。"

Statement (a : Int) (h : 0 < a) : (a ∣ -a) ∧ ((-a) ∣ a) ∧ a ≠ -a := by
  Hint "两个方向都可使用商 -1；分别处理两个整除和不等式。输入 `constructor`。"
  Hint (hidden := true) "若 a = -a，线性算术将推出 a=0，与 h 矛盾。"
  constructor
  ·
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨-1, by ring⟩`。"
    exact ⟨-1, by ring⟩
  ·
    Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
    constructor
    ·
      Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨-1, by ring⟩`。"
      exact ⟨-1, by ring⟩
    ·
      Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
      omega

Conclusion "正整数和它的相反数只相差一个可逆因子。"
