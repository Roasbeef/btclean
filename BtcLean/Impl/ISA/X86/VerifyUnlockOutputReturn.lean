import BtcLean.Impl.ISA.X86.VerifyUnlockOutputPayload

/-!
  # The x86-64 output return and loop increment

    The guard and outer loop counters come from the exact saved slots.
  The return therefore advances the same row in SignatureHash.

  Checked claims:
  * The checked RET restores the original index, displacement and link.
  * Advancing that index either selects the next row or reaches the lock time.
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

/-- The linked return restores the caller's RSP and index, byte
displacement, zero SINGLE selector, output count and writer. -/
theorem RowLive.leave (h : RowLive body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 78) :
    ∃ out, Returns permissions s (· = out) ∧ out.pc = coreAMD64SignatureHashBase + 2089 ∧
      out.mem = s.mem ∧ OutputRegs out body.outputs.val.length ∧ RowRegs out j := by
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨guard, idx, pos, link⟩ := h.saved
  obtain ⟨top, count, ctx, off, tx, fs, df⟩ := h.kept
  obtain ⟨ret, out, path, decoded, done, site, mem, tls, sp, bx, bp, total, obj, flag, ptr⟩ :=
    Eval.RowWriter.leave (fs := s.fsBase) (f := s.flags) code ex top (readable (by decide))
      (by rw [fs]; exact readable (by decide)) (by rw [fs]; exact guard)
      (by rw [link]; decide)
  rw [← pc] at path
  exact ⟨out, ⟨ret, out, path, decoded, done, rfl⟩, site.trans link, mem,
    ⟨sp, ptr.trans tx, obj.trans ctx, total.trans count, tls.trans fs,
      (CheckedTrace.direction (path.tail done)).trans df⟩,
    bx.trans idx, bp.trans pos, by rw [flag, off]⟩

/-- The output writer returns to the actual loop increment and then
either reaches the next output choice or dispatches to the lock time. -/
theorem RowLive.advance (h : RowLive body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 78)
    (complete : bytes = outputBytes body i hash signature size (j + 1)) :
    ∃ back out, Returns permissions s (· = back) ∧
      back.pc = coreAMD64SignatureHashBase + 2089 ∧ CheckedTrace permissions back out ∧
      out.mem = s.mem ∧ OutputPosition body i coin hash signature size (j + 1) out := by
  obtain ⟨back, ret, site, mem, ⟨sp, tx, writer, total, tls, df⟩, bx, bp, off⟩ := h.leave pc
  obtain ⟨code, ex⟩ := h.source.text
  rw [← mem] at code
  obtain ⟨_, out, path, next, heap, fs, top, ptr, ctx, count, flag, idx, pos⟩ :=
    outputNext (fs := back.fsBase) (f := back.flags) code ex bx bp total
      h.active h.source.limits.outputs
  rw [← site] at path
  have same := heap.trans mem
  refine ⟨back, out, ret, site, path, same, ⟨same.symm ▸ h.source, ⟨top.trans sp, ptr.trans tx,
    ctx.trans writer, count.trans total, fs.trans tls, path.direction.trans df⟩, ?_⟩, ?_⟩
  · rw [same, ← complete]
    exact h.data
  split_ifs at next ⊢
  · exact next
  exact ⟨next, idx, pos, by rw [flag, off]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
