import BtcLean.Impl.ISA.RV64.EngineWitnessCloneBuild
import BtcLean.Impl.ISA.RV64.ExecuteCloneRows

/-!
  # Allocating the input records

  Checked claims:
  * The original transaction supplies both counts to the record request.
  * The call retains the local header, caller link and transaction pointer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {first second : Memory} {s x : State}

/-- The helper saves the input count before requesting the row storage. -/
structure CloneRows (body : TxBody) (s x : State) : Prop where
  /-- The reload and request use only the old permissions. -/
  trace : CheckedTrace permissions s x
  /-- Both operands are actual source lengths. -/
  request : CloneRequest (p := permissions) cloneSP 202 0x532940 body.inputs.val.length x
  /-- This interval changes just the count slot. -/
  mem : x.mem = storeLE 8 s.mem (cloneSP + 40) (word body.inputs.val.length)

/-- The count store preserves all local header fields. -/
theorem CloneRows.fields (rows : CloneRows body s x) (header : CloneBuilt body v s) :
    CloneLocal body x.mem := by
  rw [rows.mem]
  exact header.fields.save (by decide) (by decide)

/-- The record request preserves the caller and signing frame. -/
theorem CloneRows.kept (rows : CloneRows body s x) : CloneFrame s.mem x.mem := by
  rw [rows.mem]
  exact CloneFrame.stack (Framed.write (by decide) (fun _ _ _ => rfl))
    (DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)

/-- The original input count is used even though a newly allocated
table with the same count is available in the local header. -/
theorem CloneBuilt.rows (entry : CloneAt body i method ptr code t c)
    (start : CloneReserve body.inputs.val.length c a)
    (pair : ClonePair body entry.space first second a b u v)
    (header : CloneBuilt body v s) :
    ∃ x, CloneRows body s x := by
  have frame := start.kept.trans (pair.kept.trans header.kept)
  have image := entry.clone.after frame.kept
  have count : readLE s.mem (s.regs 5 + 16) 8 = word body.inputs.val.length := by
    have n := entry.tx.ins.2.1
    rw [entry.call.arg, BitVec.add_assoc (window 0 + 8)] at n
    rw [header.ptr]
    exact (frame.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans n
  obtain ⟨z, path, target, link, sp, g, kind, len, cap, stored⟩ :=
    cloneRows (r := s.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide))
      (by rw [header.ptr]; exact ⟨by decide, readable (by decide)⟩)
      (by decide) header.caller.1
  rw [← header.pc] at path
  rw [count] at len cap stored
  have saved : CloneFrame s.mem z.mem := by
    rw [stored]
    exact CloneFrame.stack (Framed.write (by decide) (fun _ _ _ => rfl))
      (DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)
  obtain ⟨x, tail, call, mem⟩ :=
    cloneJump (r := z.regs) (entry.stack.after (frame.trans saved).kept)
      link sp (g.trans header.caller.2) kind len cap
  rw [← target] at tail
  exact ⟨x, path.trans tail, call, mem.trans stored⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
