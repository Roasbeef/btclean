import BtcLean.Impl.ISA.Tape.Content

/-!
  # The computation of one instruction

  An instruction that writes a register computes a few word operations. A recipe lists them. The
  symbolic run evaluates it for descriptions, and the machine computes its value.

  Checked claims:
  * The evaluation of a recipe describes its value.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A computation from registers and constants. -/
inductive Recipe where
  /-- The contents of a register. -/
  | reg (i : Nat)
  /-- A constant. -/
  | num (c : Nat)
  /-- A word operation. -/
  | op (o : Binary) (a b : Recipe)

namespace Recipe

/-- The value for the contents of the registers. -/
def value (r : Nat → Word) : Recipe → Word
  | reg i => r i
  | num c => BitVec.ofNat 64 c
  | op o a b => o.apply (a.value r) (b.value r)

/-- Evaluate a recipe for a description of the registers. -/
def eval (t : Log) (r : Nat → Content) : Recipe → Log × Content
  | reg i => (t, r i)
  | num c => (t, .const c)
  | op o a b => Log.next (a.eval t r) fun t x => Log.next (b.eval t r) fun t y => x.apply t o y

variable {W : World} {t : Log} {r : Nat → Word} {s : Nat → Content}

/-- The evaluation of a recipe describes its value. -/
theorem eval_gives (e : Recipe) (sound : t.Sound W.inputs) (held : ∀ i, (s i).Holds W t (r i)) :
    Content.Gives W t (e.eval t s) (e.value r) := by
  induction e generalizing t with
  | reg i => exact .here sound (held i)
  | num c => exact .here sound (Content.const_holds c)
  | op o a b ha hb =>
    refine (ha sound held).next fun more sound x => ?_
    refine (hb sound fun i => (held i).later more).next fun more sound y => ?_
    exact Content.apply_gives sound (x.later more) y

theorem eval_grows (e : Recipe) : t.Grows (e.eval t s).1 := by
  induction e generalizing t with
  | reg i => exact .refl
  | num c => exact .refl
  | op o a b ha hb => exact .next ha (.next hb Content.apply_grows)

end Recipe

end BtcLean.Impl.ISA.Tape
