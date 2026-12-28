import BtcLean.Impl.ISA.Tape.Binary
import BtcLean.Impl.ISA.Tape.Fresh

/-!
  # Operations on two words as integers

  Checked claims:
  * The result of the analysis describes the result of the operation.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- Continue with the results of an analysis. -/
def after {α : Type} (x : Option (Domain × Num)) (k : Domain → Num → Option α) : Option α :=
  match x with
  | some (s, y) => k s y
  | none => none

/-- The number with all bits below the highest one. -/
def ones (high : Int) : Int := match high with
  | .ofNat n => match n with
    | 0 => .ofNat 0
    | n => .ofNat (2 <<< n.log2 - 1)
  | .negSucc _ => Domain.top

/-- The bounds of a mask with one row of bits. -/
def row (c : Nat) : Option (Nat × Nat) := match c with
  | 0 => none
  | c =>
    forceNat (c.log2 + 1) fun h => forceNat (((1 <<< h) - c).log2) fun l =>
    match c.beq ((1 <<< h) - (1 <<< l)) && Nat.ble l h with
    | true => some (h, l)
    | false => none

/-- All coefficients are divisible by a number. -/
def Terms.divides (c : Nat) (p : Terms) : Bool :=
  p.all fun t => same (t.2 % c) 0

namespace Domain

/-- The remainder of the division by a power of two. -/
def low (s : Domain) (x : Num) (k : Nat) : Option (Domain × Num) :=
  after (s.floor x k) fun s q => some (s, ⟨x.terms.add (q.terms.scale (-(1 <<< k : Nat))), 0,
    .ofNat (1 <<< k - 1)⟩)

/-- The conjunction with a mask. -/
def mask (s : Domain) (x : Num) (c : Nat) : Option (Domain × Num) := match row c with
  | some (h, l) => after (s.low x h) fun s a => match l with
    | 0 => some (s, a)
    | l => after (s.low x l) fun s b => some (s, ⟨(a.sub b).terms, 0, .ofNat c⟩)
  | none => match c with
    | 0 => some (s, .const 0)
    | c => s.fresh (.ofNat c)

/-- The conjunction of two words. -/
def meet (s : Domain) (x y : Num) : Option (Domain × Num) := match x.constant, y.constant with
  | _, some (.ofNat c) => s.mask x c
  | some (.ofNat c), _ => s.mask y c
  | _, _ => s.fresh (least' x.high y.high)
where
  /-- The smaller bound. -/
  least' (a b : Int) : Int := Num.least a b

/-- The disjunction of two words. If their bits are disjoint, it is a sum. -/
def join (s : Domain) (x y : Num) : Option (Domain × Num) :=
  match apart x y || apart y x with
  | true => some (s, x.add y)
  | false => s.fresh (ones (Num.most x.high y.high))
where
  /-- The first number is a multiple of a power of two that is greater than the second. -/
  apart (x y : Num) : Bool := match ones y.high with
    | .ofNat m => x.terms.divides (m + 1)
    | .negSucc _ => false

/-- The exclusive disjunction of two words. -/
def flip (s : Domain) (x y : Num) : Option (Domain × Num) := match full x y, full y x with
  | true, _ => some (s, x.sub y)
  | _, true => some (s, y.sub x)
  | _, _ => s.fresh (ones (Num.most x.high y.high))
where
  /-- The first number is a constant with all bits that the second one can have. -/
  full (x y : Num) : Bool := match x.constant with
    | some c => same c (ones y.high) || same c (ones c) && atMost y.high c
    | none => false

/-- One if the first integer is less than the second, and zero otherwise. The difference must
not be less than `-2 ^ 64`. -/
def below (s : Domain) (x : Num) : Option (Domain × Num) :=
  after (s.floor x 64) fun s q => some (s, ⟨q.terms.scale (-1), 0, 1⟩)

/-- The number with sign of a word. -/
def signed (s : Domain) (x : Num) : Option (Domain × Num) :=
  after (s.canon (x.add (.const 0x8000000000000000))) fun s y =>
    some (s, y.add (.const (-0x8000000000000000)))

/-- The product of two integers, or a new unknown. -/
def product (s : Domain) (x y : Num) (shift : Nat) : Option (Domain × Num) :=
  match x.mul y with
  | some z => z.force fun z => s.floor z shift
  | none => s.fresh top

/-- The result of an operation on two words. -/
def apply (s : Domain) (op : Binary) (a b : Num) : Option (Domain × Num) := match op with
  | .add => some (s, a.add b)
  | .sub => some (s, a.sub b)
  | .mul => after (s.canon a) fun s x => after (s.canon b) fun s y => s.product x y 0
  | .high => after (s.canon a) fun s x => after (s.canon b) fun s y => s.product x y 64
  | .highSigned => after (s.signed a) fun s x => after (s.signed b) fun s y => s.product x y 64
  | .and => after (s.canon a) fun s x => after (s.canon b) fun s y => s.meet x y
  | .or => after (s.canon a) fun s x => after (s.canon b) fun s y => s.join x y
  | .xor => after (s.canon a) fun s x => after (s.canon b) fun s y => s.flip x y
  | .left => match b.constant with
    | some (.ofNat c) => some (s, a.times (.ofNat (1 <<< (c % 64))))
    | _ => s.fresh top
  | .right => match b.constant with
    | some (.ofNat c) => after (s.canon a) fun s x => s.floor x (c % 64)
    | _ => s.fresh top
  | .rightSigned => match b.constant with
    | some (.ofNat c) => after (s.signed a) fun s x => s.floor x (c % 64)
    | _ => s.fresh top
  | .less => after (s.canon a) fun s x => after (s.canon b) fun s y => s.below (x.sub y)
  | .lessSigned => after (s.signed a) fun s x => after (s.signed b) fun s y => s.below (x.sub y)
  | .equal => s.fresh 1

end Domain

end BtcLean.Impl.ISA.Tape
