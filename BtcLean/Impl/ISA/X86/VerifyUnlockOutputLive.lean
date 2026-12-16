import BtcLean.Impl.ISA.X86.VerifyUnlockOutputFrameSlots

/-!
  # The live output writer

  Both the CompactSize and SHA calls preserve the actual output
  index, original transaction and active script address. Only the
  receiver contents change at each field boundary.

  Checked claims:
  * The measured size and pointer use the active original output.
  * Each nested call preserves the live row and carries its new SHA prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

open Core.Legacy (OutputAt)

/-- Nonvolatile registers across the writer's three nested calls. -/
def RowPreserved (s out : State) : Prop :=
  out.regs 3 = s.regs 3 ∧ out.regs 5 = s.regs 5 ∧ out.regs 12 = s.regs 12 ∧
  out.regs 13 = s.regs 13 ∧ out.regs 14 = s.regs 14 ∧ out.regs 15 = s.regs 15

/-- The state within one output after saving the caller and between field writes. -/
structure RowLive (body : TxBody) (i : Nat) (coin : Coin) (j : Nat)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The current output belongs to the selected transaction. -/
  active : j < body.outputs.val.length
  /-- The caller and all mapped functions remain available. -/
  source : OutputSource body i coin s.mem
  /-- The caller's saved row number, displacement, guard and return remain intact. -/
  saved : RowSlots s.mem j
  /-- The two saved base registers point at the script and writer. -/
  args : s.regs 3 = rowAddress j + 8 ∧ s.regs 5 = writerContext
  /-- The count, receiver, original transaction and thread are live. -/
  kept : s.regs 4 = rowSP ∧ s.regs 12 = word body.outputs.val.length ∧
    s.regs 13 = writerContext ∧ (s.regs 14).truncate 8 = 0 ∧ s.regs 15 = transaction ∧
    s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- The SHA state has the exact current prefix. -/
  data : Core.Sha.Buffered s.mem writerContext bytes

/-- The script object's size, pointer and original bytes correspond to the
active amount. The vector cannot be stored inline at this address. -/
theorem RowLive.script (h : RowLive body i coin j bytes s) :
    let script := (body.outputs.val[j]'h.active).scriptPubKey.code.val
    readLE s.mem (s.regs 3 + 28) 4 = word (script.length + 29) ∧
    readLE s.mem (s.regs 3) 8 = rowScript body j ∧ script.length ≤ 2 ^ 20 ∧
    Core.ScriptRange s.mem (rowScript body j) (rowScript body j + word script.length) script := by
  obtain ⟨fields, data⟩ := h.source.fields.2.output j h.active
  have ext := fields.storage (Core.Legacy.outputBounds h.source.limits h.active).2.2
  rw [h.args.1]
  exact ⟨ext.1, ext.2, le_trans (List.le_sum_of_mem
    (List.mem_map.mpr ⟨_, List.getElem_mem h.active, rfl⟩)) h.source.limits.locking, data⟩

/-- The call preserves the six nonvolatile words, restores the stack
and leaves the updated prefix in the original receiver. -/
theorem RowLive.after {dest link ptr len : Word}
    (h : RowLive body i coin j bytes s)
    (step : AtCall s.mem rowSP s.fsBase s.regs dest link ptr len call)
    (frame : RowFrame call.mem out.mem) (kept : RowPreserved call out)
    (top : out.regs 4 = rowSP) (thread : out.fsBase = 0x6000 ∧ out.directionFlag = false)
    (stream : Core.Sha.Buffered out.mem writerContext data) :
    RowLive body i coin j data out := by
  obtain ⟨_, _, heap, _, _, _, _, a, b, c, d, e, f⟩ := step
  have full : RowFrame s.mem out.mem := by
    refine RowFrame.trans ?_ frame
    rw [heap]
    exact RowFrame.push _ _
  obtain ⟨_, count, ctx, off, txPtr, _⟩ := h.kept
  obtain ⟨ra, rb, rc, rd, re, rf⟩ := kept
  exact ⟨h.active, h.source.after full.outer, h.saved.after full,
    ⟨ra.trans (a.trans h.args.1), rb.trans (b.trans h.args.2)⟩, ⟨top,
    rc.trans (c.trans count), rd.trans (d.trans ctx), by rw [re, e, off],
    rf.trans (f.trans txPtr), thread⟩, stream⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
