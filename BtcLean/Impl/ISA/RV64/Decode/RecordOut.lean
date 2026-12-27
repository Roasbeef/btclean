import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.BufferAt

/-!
  # The results of btcd's readers for inputs and outputs

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function has read the record `y`. Its script is in the script buffer, and
the reader is behind the record. If the bytes end too early, X10 has an error. -/
def RecordOut {α : Type} (G : Program) (S : Given) (m : Memory) (b a : Word) (s : Arena)
    (script : α → List UInt8) (fields : Memory → Word → α → Prop)
    (x : Option (α × List UInt8)) (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (y, rest) => q 10 = 0#64 ∧ BufferAt G S heap b rest ∧
      ∃ t p, ArenaStep G m heap a s t p (script y).length (8 * G.fee) ∧
        Fresh G m heap [s.free] (p, (script y).length) ∧ fields heap p y
  | none => q 10 ≠ 0#64 ∧ ∃ t p n, ArenaStep G m heap a s t p n (8 * G.fee) ∧
      Fresh G m heap [s.free] (p, n)

end BtcLean.Impl.ISA.RV64.Decode
