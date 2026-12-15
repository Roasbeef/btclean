import BtcLean.Impl.ISA.X86.EngineWitnessCloneLocal
import BtcLean.Impl.ISA.X86.ExecuteCloneRequest

/-!
  # Recovering the copied header at the third call

  Checked claims:
  * The checked local stores carry the original version, lock time
    and counts, together with both returned pointers.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {space : TxCopy.Buffers permissions body}

private theorem lowFour (m : Memory) (x : Word) :
    (readLE m x 4).truncate 32 = (readLE m x 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The source table and input count match the selected transaction
after the helper's framed writes and all earlier responses. -/
theorem CloneRequest.source (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (frame : CloneFrame b.mem heap) :
    readLE heap (window 0 + 8 + 8) 8 = 0x1000000 ∧
    readLE heap (window 0 + 8 + 16) 8 = word body.inputs.val.length := by
  rw [start.original frame (by decide) (by decide), start.original frame (by decide) (by decide),
    ← entry.call.arg]
  have count := entry.tx.ins.2.1
  rw [BitVec.add_assoc] at count
  exact ⟨entry.tx.ins.1, count⟩

/-- The checked stores copy the two four-byte scalars and install
the actual table addresses, lengths and capacities in the local. -/
theorem ClonePair.fields (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (pair : ClonePair body space first second b c d e)
    (fields : CloneFields e.mem heap cloneSP (window 0 + 8) (e.regs 0)) :
    CloneLocal body heap := by
  obtain ⟨ip, n, k⟩ := pair.saved start
  obtain ⟨version, inputs, count, capacity, outputs, length, room, last⟩ := fields
  refine ⟨?_, inputs.trans ip, count.trans n, capacity.trans n, outputs.trans pair.outputs.ptr,
    length.trans k, room.trans k, ?_⟩
  · rw [version, lowFour, start.original pair.kept (by decide) (by decide),
      ← entry.call.arg, entry.tx.version]
    simp
  rw [last, lowFour, start.original pair.kept (by decide) (by decide),
    ← entry.call.arg, entry.tx.lockTime]
  simp

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
