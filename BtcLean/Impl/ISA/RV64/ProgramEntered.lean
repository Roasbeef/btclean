import BtcLean.Impl.ISA.RV64.ScriptHashEntered

/-!
  # Step at the first opcode of the script of a witness program on RV64

  This record describes the loop after a successful witness program. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Entered)

/-- The state `u` at the first opcode of the script
at `o`. The memory `m` is
the one at the end of the locking script and `heap` the one after the last
runtime call. The inputs `J` contain the inputs `I`. -/
structure ProgramEntered (p : Permissions) (H : GoHeap) (I J : Word → Prop) (m heap : Memory)
    (old g vm arr main ra o cap wit : Word) (script : List UInt8) (items depth spent : Nat)
      (u : State) :
    Prop where
  /-- All inputs stay inputs. -/
  wide : ∀ x, I x → J x
  /-- They are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- The heap that was spent. -/
  grown : H.Grown spent m heap
  /-- The loop calls Step. The saved items are the ones on the stack. -/
  entered : Entered p H J heap heap old g vm arr main ra o cap main script
    depth items u
  /-- The new script is an input. -/
  parsed : ParseInput p J heap old g o cap script
  /-- The items on the stack have the headers of the witness. -/
  placed : ∀ j, j < items → ∀ x ∈ [(0 : Word), 8, 16],
    readLE heap (main + word (24 * j) + x) 8 = readLE m (wit + word (24 * j) + x) 8
  /-- The arguments of NewEngine and the witness program are unchanged. -/
  field : ∀ off n, off + n ≤ 104 ∨ 384 ≤ off ∧ off + n ≤ 440 →
    readLE heap (vm + word off) n = readLE m (vm + word off) n

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
