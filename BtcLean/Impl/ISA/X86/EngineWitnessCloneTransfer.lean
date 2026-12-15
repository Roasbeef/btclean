import BtcLean.Impl.ISA.X86.EngineWitnessCloneAccess
import BtcLean.Impl.ISA.X86.ExecuteCloneByte
import BtcLean.Impl.ISA.X86.ExecuteClonePut

/-!
  # One complete input before publication

  Checked claims:
  * The indexed read and all six vector stores use only the three
    grants and reach the table length check at +515.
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

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- A completed input row awaits its own pointer store. -/
structure CloneTransfer (space : TxCopy.Buffers permissions body)
    (i n : Nat) (z w : State) : Prop where
  /-- The checked path uses the permission map after the third grant. -/
  trace : CheckedTrace space.inputs.grant z w
  /-- The next instruction reads the local table length. -/
  pc : w.pc = btcdAMD64ShallowCopyTxBase + 515
  /-- The live stack, thread, segment and zero vector still belong to the caller. -/
  caller : w.regs 4 = z.regs 4 ∧ w.regs 5 = z.regs 5 ∧ w.regs 14 = z.regs 14 ∧
    w.fsBase = z.fsBase ∧ w.regs 46 = z.regs 46 ∧ w.regs 47 = z.regs 47
  /-- The allocation, cursor, source and bounds have not changed. -/
  args : w.regs 0 = z.regs 0 ∧ w.regs 1 = z.regs 1 ∧ w.regs 2 = z.regs 2 ∧
    w.regs 6 = z.regs 6 ∧ w.regs 7 = z.regs 7 ∧ w.regs 8 = z.regs 8
  /-- BX identifies the newly written row. -/
  pointer : w.regs 3 = TxCopy.inputRows + word (96 * n)
  /-- The six vector stores read the selected source record. -/
  mem : w.mem = copyFields z.mem (TxFixture.inputPtr i n) (TxCopy.inputRows + word (96 * n)) 12

/-- The live cursor and matching bounds drive the in-range branch.
The actual pointer read supplies the complete source row. -/
theorem CloneInput.transfer (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) : ∃ w, CloneTransfer entry.space i n z w := by
  have prev := CloneInput.prior entry.space
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept loop.kept)
  have small := lt.trans_le entry.tx.limits.inputs
  obtain ⟨slot, read⟩ := inputReadable i small
  have fresh := (CloneInput.fresh small).1
  have write := (CloneInput.access entry.space lt).2
  have address := loop.slot entry start lt
  obtain ⟨signed, fit⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  have scale : 8 * z.regs 1 = word (8 * n) := by
    rw [loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  have read' : UserSpan entry.space.inputs.grant.readable (TxFixture.inputPtr i n) 96 :=
    read.mono (fun x h => ⟨h.1, prev.2.1 x h.2⟩)
  obtain ⟨_, v, path, pc, sp, bp, g, fs, l, h, ax, cx, dx, si, di, len, src, dst, mem⟩ :=
    cloneActive (p := entry.space.inputs.grant) (r := z.regs) (f := z.flags) (fs := z.fsBase)
      image ex (by rw [loop.cursor, loop.counts.1]; exact signed)
      (by rw [loop.cursor, loop.counts.2]; exact fit)
      (by rw [loop.origin.2, scale]; exact slot.mono (fun x h => ⟨h.1, prev.2.1 x h.2⟩))
      (by rw [address]; simpa using read'.field 0 1 (by decide)) (cloneRead prev (by decide))
      (start.disabled entry loop.kept)
  rw [← loop.pc] at path
  have target : v.regs 3 = TxCopy.inputRows + word (96 * n) := by
    rw [dst, loop.dest, loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  obtain ⟨_, w, step, test, rs, rb, rg, tls, lo, hi, ra, rc, rd, r6, r7, r8, row, writes⟩ :=
    cloneRecord (p := entry.space.inputs.grant) (r := v.regs) (f := v.flags) (fs := v.fsBase)
      image ex (fresh.avoid (read.mono (fun _ h => h.2))) read' write (src.trans address) target
  rw [← pc, ← mem] at step
  exact ⟨w, path.trans step, test, ⟨rs.trans sp, rb.trans bp, rg.trans g, tls.trans fs,
    lo.trans l, hi.trans h⟩, ⟨ra.trans ax, rc.trans cx, rd.trans dx, r6.trans si, r7.trans di,
    r8.trans len⟩, row, writes⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
