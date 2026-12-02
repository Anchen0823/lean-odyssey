import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 7
Title "相反数带来的反例"
Introduction "把相互整除的判等方法放到整数上，构造一族反例。"

Statement (a : Int) (h : 0 < a) : (a ∣ -a) ∧ ((-a) ∣ a) ∧ a ≠ -a := by
  Hint "两个方向都可使用商 -1；分别处理两个整除和不等式。"
  Hint (hidden := true) "若 a = -a，线性算术将推出 a=0，与 h 矛盾。"
  constructor
  · exact ⟨-1, by ring⟩
  · constructor
    · exact ⟨-1, by ring⟩
    · omega

Conclusion "正整数和它的相反数只相差一个可逆因子。"
