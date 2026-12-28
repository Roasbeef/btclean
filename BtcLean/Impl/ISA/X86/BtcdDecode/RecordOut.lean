import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.BufferAt

/-!
  # A record that btcd has read on x86-64

  The readers of inputs and outputs fill a structure and take room for its script.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaStep BufferAt)

/-- The function has read the record `y`. Its script is in the script buffer, and
the reader is behind the record. If the bytes end too early, RAX has an error. -/
def RecordOut {α : Type} (G : RV64.Go.Program) (S : Given) (m : Memory) (b a : Word) (s : Arena)
    (script : α → List UInt8) (fields : Memory → Word → α → Prop)
    (x : Option (α × List UInt8)) (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (y, rest) => q 0 = 0#64 ∧ BufferAt G S heap b rest ∧
      ∃ t p, ArenaStep G m heap a s t p (script y).length (8 * G.fee) ∧
        Fresh G m heap [s.free] (p, (script y).length) ∧ fields heap p y
  | none => q 0 ≠ 0#64 ∧ ∃ t p n, ArenaStep G m heap a s t p n (8 * G.fee) ∧
      Fresh G m heap [s.free] (p, n)

end BtcLean.Impl.ISA.X86.BtcdDecode
