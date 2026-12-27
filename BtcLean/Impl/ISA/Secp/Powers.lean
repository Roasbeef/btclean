import BtcLean.Impl.ISA.Secp.Link

/-!
  # Chains of squares and products

  A chain of squares and products of one element gives powers of it. The
  exponents follow from the steps alone.

  Checked claims:
  * `powers_hold`: if the steps hold, each listed element is the power with the
    listed exponent.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape

/-- The exponent of an element of the list. -/
def exponent (x : List Operand) : List (List Operand × Nat) → Option Nat
  | [] => none
  | (y, n) :: rest => if x = y then some n else exponent x rest

/-- The exponents after the squares and products of a run. -/
def powers (known : List (List Operand × Nat)) : List Link → List (List Operand × Nat)
  | [] => known
  | .sqr x z :: rest => match exponent x known with
    | some n => powers ((z, n + n) :: known) rest
    | none => powers known rest
  | .mul x y z :: rest => match exponent x known, exponent y known with
    | some n, some m => powers ((z, n + m) :: known) rest
    | _, _ => powers known rest
  | _ :: rest => powers known rest

private theorem exponent_holds {w : Nat → Word} {b : ZMod BtcLean.Secp256k1.fieldPrime}
    {x : List Operand} {n : Nat} : ∀ {known : List (List Operand × Nat)},
    (∀ p ∈ known, field w p.1 = b ^ p.2) → exponent x known = some n → field w x = b ^ n
  | [], _, h => nomatch h
  | (y, m) :: rest, all, h => by
    rw [exponent] at h
    split at h
    · rename_i same
      cases h
      exact same ▸ all _ (.head _)
    · exact exponent_holds (fun p mem => all p (.tail _ mem)) h

/-- Each listed element is the power with the listed exponent. -/
theorem powers_hold {F : Calls} {w : Nat → Word} {b : ZMod BtcLean.Secp256k1.fieldPrime} :
    ∀ (links : List Link) (known : List (List Operand × Nat)),
      (∀ p ∈ known, field w p.1 = b ^ p.2) → (∀ l ∈ links, l.Holds F w) →
      ∀ p ∈ powers known links, field w p.1 = b ^ p.2
  | [], _, all, _ => all
  | l :: rest, known, all, holds => by
    have one := holds l (.head _)
    have more : ∀ l ∈ rest, l.Holds F w := fun l mem => holds l (.tail _ mem)
    have add {z : List Operand} {n : Nat} (h : field w z = b ^ n) :
        ∀ p ∈ (z, n) :: known, field w p.1 = b ^ p.2 :=
      List.forall_mem_cons.mpr ⟨h, all⟩
    cases l with
    | sqr x z =>
      rw [powers]
      split
      · rename_i n found
        refine powers_hold rest _ (add ?_) more
        rw [show field w z = field w x * field w x from one, exponent_holds all found,
          ← pow_add]
      · exact powers_hold rest known all more
    | mul x y z =>
      rw [powers]
      split
      · rename_i n m first second
        refine powers_hold rest _ (add ?_) more
        rw [show field w z = field w x * field w y from one, exponent_holds all first,
          exponent_holds all second, ← pow_add]
      · exact powers_hold rest known all more
    | normal => exact powers_hold rest known all more
    | weak => exact powers_hold rest known all more
    | zero => exact powers_hold rest known all more
    | pick => exact powers_hold rest known all more
    | call => exact powers_hold rest known all more
    | line => exact powers_hold rest known all more

end BtcLean.Impl.ISA.Secp
