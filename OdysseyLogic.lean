import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

namespace OdysseyLogic

/-- 命题公式，原子用自然数编号。 -/
inductive Formula where
  | atom (i : ℕ)
  | neg (p : Formula)
  | both (p q : Formula)
  | either (p q : Formula)
  deriving DecidableEq

def Formula.eval (v : ℕ → Bool) : Formula → Bool
  | .atom i => v i
  | .neg p => !(p.eval v)
  | .both p q => p.eval v && q.eval v
  | .either p q => p.eval v || q.eval v

def Formula.occurs (i : ℕ) : Formula → Prop
  | .atom j => i = j
  | .neg p => p.occurs i
  | .both p q | .either p q => p.occurs i ∨ q.occurs i

def Formula.nodes : Formula → ℕ
  | .atom _ => 1
  | .neg p => p.nodes + 1
  | .both p q | .either p q => p.nodes + q.nodes + 1

def Entails (p q : Formula) : Prop := ∀ v, p.eval v = true → q.eval v = true

def Formula.negations : Formula → ℕ
  | .atom _ => 0
  | .neg p => p.negations + 1
  | .both p q | .either p q => p.negations + q.negations

/-- 否定范式的否定信息只出现在文字中。 -/
inductive Normal where
  | literal (i : ℕ) (negated : Bool)
  | both (p q : Normal)
  | either (p q : Normal)
  deriving DecidableEq

def Normal.eval (v : ℕ → Bool) : Normal → Bool
  | .literal i negated => if negated then !(v i) else v i
  | .both p q => p.eval v && q.eval v
  | .either p q => p.eval v || q.eval v

def Normal.nodes : Normal → ℕ
  | .literal _ _ => 1
  | .both p q | .either p q => p.nodes + q.nodes + 1

/-- 当 negated 为真时，把输入公式的否定转成范式。递归只依赖输入的子树。 -/
def Formula.normalize : Formula → Bool → Normal
  | .atom i, sign => .literal i sign
  | .neg p, sign => p.normalize (!sign)
  | .both p q, false => .both (p.normalize false) (q.normalize false)
  | .both p q, true => .either (p.normalize true) (q.normalize true)
  | .either p q, false => .either (p.normalize false) (q.normalize false)
  | .either p q, true => .both (p.normalize true) (q.normalize true)

end OdysseyLogic
