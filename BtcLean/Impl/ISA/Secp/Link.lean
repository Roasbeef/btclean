import BtcLean.Crypto.Secp256k1.FieldBridge
import BtcLean.Impl.ISA.Secp.Multiply
import BtcLean.Impl.ISA.Tape.Reduces

/-!
  # Steps of a computation with field elements

  A run that calls the field functions gives a list of word operations. A link describes several of
  them as one step with field elements.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- The field element in five words. -/
def field (w : Nat → Word) (x : List Operand) : ZMod fieldPrime :=
  (element (x.map (·.of w)) : ZMod fieldPrime)

/-- Five words with these numbers. -/
def nodes (l : List Nat) : List Operand := l.map .node

/-- Five words, from number `n` on. -/
def five (n : Nat) : List Operand := nodes [n, n + 1, n + 2, n + 3, n + 4]

/-- The element one. -/
def one : List Operand := [.const 1, .const 0, .const 0, .const 0, .const 0]

/-- One step. -/
inductive Link where
  /-- `z` is the result of the product function for `x` and `y`. -/
  | mul (x y z : List Operand)
  /-- `z` is the result of the square function for `x`. -/
  | sqr (x z : List Operand)
  /-- `z` is the result of a reduction of `x` by function `f`. -/
  | normal (f : Nat) (x z : List Operand)
  /-- `z` is the result of the function that gives small limbs. -/
  | weak (x z : List Operand)
  /-- `z` is the result of a comparison with zero by function `f`. -/
  | zero (f : Nat) (x : List Operand) (z : Operand)
  /-- `z` is `x` if the condition is not zero, and `y` otherwise. -/
  | pick (c : Operand) (x y z : List Operand)
  /-- `z` is words `j` and later of the result of function `f` for the words `x`. -/
  | call (f : Nat) (x : List Operand) (j : Nat) (z : List Operand)
  /-- `z` is a sum of multiples of elements. -/
  | line (z : List Operand) (l : List (Int × List Operand))
  deriving Repr, Inhabited

namespace Link

/-- The operands are numbered words with these operations. -/
def ops (ops : List Operation) (last : Nat) (f : Nat → Operation) : Nat → List Operand → Bool
  | _, [] => true
  | j, .node i :: rest => decide (operationAt ops last i = some (f j)) && Nat.ble i last &&
      Link.ops ops last f (j + 1) rest
  | _, _ => false

/-- The choices of the words of an element. -/
def picks (ops : List Operation) (last : Nat) (c : Operand) :
    List Operand → List Operand → List Operand → Bool
  | x :: xs, y :: ys, .node i :: zs => decide (operationAt ops last i = some (.choose c x y)) &&
      Nat.ble i last && picks ops last c xs ys zs
  | [], [], [] => true
  | _, _, _ => false

/-- The operations of a step are in the list. -/
def fits (l : List Operation) (last : Nat) : Link → Bool
  | .mul x y z => Link.ops l last (.call 0 (x ++ y)) 0 z && z.length.beq 5
  | .sqr x z => Link.ops l last (.call 1 x) 0 z && z.length.beq 5
  | .normal f x z => Link.ops l last (.call f x) 0 z && z.length.beq 5 && (f.beq 2 || f.beq 3)
  | .weak x z => Link.ops l last (.call 4 x) 0 z && z.length.beq 5
  | .zero f x z => Link.ops l last (.call f x) 0 [z] && (f.beq 5 || f.beq 6)
  | .pick c x y z => picks l last c x y z
  | .call f x j z => Link.ops l last (.call f x) j z
  | .line _ _ => true

/-- The greatest number of a result word, or `d` if it has no result word. -/
def top (d : Nat) : Link → Nat
  | .mul _ _ z | .sqr _ z | .normal _ _ z | .weak _ z | .pick _ _ _ z | .call _ _ _ z =>
    z.foldl (fun n o => match o with | .node i => bif Nat.ble n i then i else n | .const _ => n) 0
  | .zero _ _ (.node i) => i
  | _ => d

/-- The operations of all steps are in the list `l0`, whose first number is `last0`. The steps are
best given from the last to the first one, so that each search can start where the one before it
ended: `l` is what is left of the list there. A step with a later result starts again from `l0`. -/
def fitsDown (l0 : List Operation) (last0 : Nat) : List Operation → Nat → List Link → Bool
  | _, _, [] => true
  | l, last, a :: rest =>
    let t := a.top last
    let m := bif Nat.ble t last then l else l0
    let n := bif Nat.ble t last then last else last0
    let s := m.drop (n - t)
    a.fits s (n - (n - t)) && fitsDown l0 last0 s (n - (n - t)) rest

private theorem at_drop {l : List Operation} {last t i : Nat} (le : t ≤ last) (small : i ≤ t) :
    operationAt (l.drop (last - t)) t i = operationAt l last i := by
  unfold operationAt
  rw [List.getElem?_drop, show last - t + (t - i) = last - i by omega]

private theorem ops_drop {l : List Operation} {last t : Nat} {f : Nat → Operation} (le : t ≤ last) :
    ∀ {j : Nat} {z : List Operand}, Link.ops (l.drop (last - t)) t f j z = true →
      Link.ops l last f j z = true
  | _, [], _ => rfl
  | j, .node i :: rest, h => by
    simp only [Link.ops, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have small := Nat.le_of_ble_eq_true h.1.2
    exact ⟨⟨(at_drop le small).symm.trans h.1.1, Nat.ble_eq_true_of_le (small.trans le)⟩,
      ops_drop le h.2⟩
  | _, .const _ :: _, h => by simp [Link.ops] at h

private theorem picks_drop {l : List Operation} {last t : Nat} {c : Operand} (le : t ≤ last) :
    ∀ {x y z : List Operand}, picks (l.drop (last - t)) t c x y z = true →
      picks l last c x y z = true
  | [], [], [], _ => rfl
  | x :: xs, y :: ys, .node i :: zs, h => by
    simp only [picks, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have small := Nat.le_of_ble_eq_true h.1.2
    exact ⟨⟨(at_drop le small).symm.trans h.1.1, Nat.ble_eq_true_of_le (small.trans le)⟩,
      picks_drop le h.2⟩
  | [], [], _ :: _, h => by simp [picks] at h
  | [], _ :: _, _, h => by simp [picks] at h
  | _ :: _, [], _, h => by simp [picks] at h
  | _ :: _, _ :: _, [], h => by simp [picks] at h
  | _ :: _, _ :: _, .const _ :: _, h => by simp [picks] at h

private theorem fits_drop {l : List Operation} {last t : Nat} {a : Link} (le : t ≤ last)
    (h : a.fits (l.drop (last - t)) t = true) : a.fits l last = true := by
  cases a with
  | mul | sqr | weak =>
    simp only [fits, Bool.and_eq_true] at h ⊢
    exact ⟨ops_drop le h.1, h.2⟩
  | normal | zero =>
    simp only [fits, Bool.and_eq_true] at h ⊢
    first
      | exact ⟨⟨ops_drop le h.1.1, h.1.2⟩, h.2⟩
      | exact ⟨ops_drop le h.1, h.2⟩
  | pick => exact picks_drop le h
  | call => exact ops_drop le h
  | line => rfl

/-- The search from the last step to the first one proves that all steps fit. -/
theorem fitsDown_fits {l : List Operation} {last : Nat} :
    ∀ {t : Nat} {links : List Link}, t ≤ last →
      fitsDown l last (l.drop (last - t)) t links = true → ∀ a ∈ links, a.fits l last = true
  | _, [], _, _, _, mem => nomatch mem
  | t, b :: rest, le, h, a, mem => by
    have step : ∃ u, u ≤ last ∧ b.fits (l.drop (last - u)) u = true ∧
        fitsDown l last (l.drop (last - u)) u rest = true := by
      simp only [fitsDown, Bool.and_eq_true] at h
      cases back : Nat.ble (b.top t) t <;> simp only [back, Bool.cond_true, Bool.cond_false] at h
      · refine ⟨last - (last - b.top t), Nat.sub_le _ _, ?_⟩
        rwa [show last - (last - (last - b.top t)) = last - b.top t by omega]
      · refine ⟨t - (t - b.top t), by omega, ?_⟩
        rwa [List.drop_drop,
          show last - t + (t - b.top t) = last - (t - (t - b.top t)) by omega] at h
    obtain ⟨u, small, here, later⟩ := step
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fits_drop small here
    · exact fitsDown_fits small later a mem

/-- The bounds that a step needs. -/
def bounds : Link → List (List Operand × List Nat)
  | .mul x y _ => [(x, magnitude 8), (y, magnitude 8)]
  | .sqr x _ => [(x, magnitude 8)]
  | .normal _ x _ => [(x, magnitude 32)]
  | .weak x _ => [(x, magnitude 32)]
  | .zero _ x _ => [(x, magnitude 32)]
  | .pick _ _ _ _ => []
  | .call _ _ _ _ => []
  | .line _ _ => []

/-- The equations that a step needs. -/
def equations : Link → List Equation
  | .line z l => [⟨weigh 52 (-1) z ++ l.flatMap fun t => weigh 52 t.1 t.2, [], fieldPrime⟩]
  | _ => []

/-- The meaning of a step. -/
def Holds (F : Calls) (w : Nat → Word) : Link → Prop
  | .mul x y z => field w z = field w x * field w y
  | .sqr x z => field w z = field w x * field w x
  | .normal _ x z => field w z = field w x ∧ element (z.map (·.of w)) < fieldPrime
  | .weak x z => field w z = field w x
  | .zero _ x z => z.of w = if field w x = 0 then 1 else 0
  | .pick c x y z => field w z = if c.of w = 0 then field w y else field w x
  | .call f x j z => z.map (·.of w) = (List.range' j z.length).map (F f (x.map (·.of w)))
  | .line z l => field w z = (l.map fun t => (t.1 : ZMod fieldPrime) * field w t.2).sum

end Link

end BtcLean.Impl.ISA.Secp
