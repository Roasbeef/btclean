import BtcLean.Impl.ISA.Tape.Apply
import BtcLean.Impl.ISA.Tape.Promise

/-!
  # Analysis of a run

  Checked claims:
  * The state of the analysis after a run is correct for the words of this run.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

namespace Domain

/-- The description of an operand. A constant with the sign bit is a negative number. -/
def read (s : Domain) : Operand → Option Sum
  | .node i => match s.nodes.find (scramble i) with
    | some t => match t.index.beq i with
      | true => some t
      | false => none
    | none => none
  | .const c => match Nat.blt c 0x8000000000000000 with
    | true => some (.one 0x100000000 (.const (.ofNat c)))
    | false => forceInt (.ofNat c - 0x10000000000000000) fun c =>
      some (.one 0x100000000 (.const c))

/-- Learn the difference of a word and one of its parts before a comparison. -/
def compare (s : Domain) (a b : Sum) : Domain := match a.without b.index b.num.terms 7 with
  | some (l, h) => s.learn ⟨(a.num.sub b.num).terms, l, h⟩
  | none => s

/-- Add a word that is no sum. -/
def push (s : Domain) (x : Num) : Domain := match s.learn x with
  | s => ⟨s.atoms, s.count, s.facts, s.nodes.insert (scramble s.size) (.one s.size x), s.size + 1⟩

/-- Add a sum. -/
def pushSum (s : Domain) (a b : Sum) : Domain := (a.num.add b.num).force fun x =>
  match s.learn x with
  | s => ⟨s.atoms, s.count, s.facts, s.nodes.insert (scramble s.size) (.plus s.size x a b),
      s.size + 1⟩

/-- Add a new word. -/
def finish : Option (Domain × Num) → Option Domain
  | some (s, x) => x.force fun x => some (s.push x)
  | none => none

/-- The selection between two words. -/
def select (s : Domain) (c x y : Num) : Option (Domain × Num) := match c.constant with
  | some c => match same c 0 with
    | true => some (s, y)
    | false => some (s, x)
  | none => match atMost 0 c.low && atMost c.high 1 with
    | true => match c.mul (x.sub y) with
      | some d => some (s, ⟨(y.add d).terms, Num.least x.low y.low, Num.most x.high y.high⟩)
      | none => s.fresh (Num.most x.high y.high)
    | false => s.fresh top

/-- The analysis proves that a word is not greater than a number. -/
def limits (s : Domain) (a : Operand) (high : Nat) : Bool := match s.read a with
  | some t => match s.canon t.num with
    | some (_, x) => atMost x.high (.ofNat high)
    | none => false
  | none => false

/-- The words respect their bounds. -/
def within (s : Domain) : List Operand → List Nat → Bool
  | [], [] => true
  | a :: rest, h :: hs => match s.limits a h with
    | true => within s rest hs
    | false => false
  | _, _ => false

/-- The greatest value of a result word. -/
def promised (s : Domain) (Ps : List Promise) (f : Nat) (args : List Operand) (j : Nat) : Int :=
  match Promise.find f Ps with
  | some P => match P.gives[j]? with
    | some h => match s.within args P.needs with
      | true => .ofNat h
      | false => top
    | none => top
  | none => top

/-- Analyse one operation. -/
def step (Ps : List Promise) (s : Domain) (op : Operation) : Option Domain := match op with
  | .binary .add a b => match s.read a, s.read b with
    | some a, some b => some (s.pushSum a b)
    | _, _ => none
  | .binary .less a b => match s.read a, s.read b with
    | some a, some b => finish ((s.compare a b).apply .less a.num b.num)
    | _, _ => none
  | .binary op a b => match s.read a, s.read b with
    | some a, some b => finish (s.apply op a.num b.num)
    | _, _ => none
  | .carry a b c => match s.read a, s.read b, s.read c with
    | some a, some b, some c => finish <|
      after (s.canon a.num) fun s x => after (s.canon b.num) fun s y =>
      after (s.canon c.num) fun s z => s.floor (x.add (y.add z)) 64
    | _, _, _ => none
  | .borrow a b c => match s.read a, s.read b, s.read c with
    | some a, some b, some c => finish <|
      after (s.canon a.num) fun s x => after (s.canon b.num) fun s y =>
      after (s.canon c.num) fun s z => match atMost z.high 1 with
        | true => s.below (x.sub (y.add z))
        | false => s.fresh 1
    | _, _, _ => none
  | .choose c a b => match s.read c, s.read a, s.read b with
    | some c, some a, some b => finish <|
      after (s.canon c.num) fun s z => after (s.canon a.num) fun s x =>
      after (s.canon b.num) fun s y => s.select z x y
    | _, _, _ => none
  | .call f args j => finish (s.fresh (s.promised Ps f args j))

/-- Analyse a run. The list has the last operation first. -/
def run (Ps : List Promise) (s : Domain) : List Operation → Option Domain
  | [] => some s
  | op :: rest => match run Ps s rest with
    | some s => s.step Ps op
    | none => none

/-- Add an input that is not greater than a number. -/
def input (s : Domain) (high : Nat) : Option Domain := finish (s.fresh (.ofNat high))

/-- The state after the inputs. The first bound belongs to the first input. -/
def inputs (s : Domain) : List Nat → Option Domain
  | [] => some s
  | h :: rest => match s.input h with
    | some s => inputs s rest
    | none => none

/-- The value of a linear combination of words. -/
def combine (s : Domain) : List (Int × Operand) → Terms → Option (Domain × Terms)
  | [], p => some (s, p)
  | (c, a) :: rest, p => match s.read a with
    | some a => match s.canon a.num with
      | some (s, x) => (p.add (x.terms.scale c)).force fun p => combine s rest p
      | none => none
    | none => none

end Domain

end BtcLean.Impl.ISA.Tape
