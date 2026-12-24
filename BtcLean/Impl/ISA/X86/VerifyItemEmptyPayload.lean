import BtcLean.Impl.ISA.X86.VerifyItemInline
import BtcLean.Impl.ISA.X86.EvalSignatureEmpty

/-!
  # An empty signature skips the payload loop

  The payload copy is skipped when the signature slot is null. Any other
  short signature takes the ordinary inline copy.

  Checked claims:
  * The count write retains the OP_0 marker and the real execution reaches the epilogue.
  * One statement covers every signature of at most 27 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- In the direct empty case the two source pointers are equal.
The checked count store preserves the already installed OP_0 byte. -/
theorem fillItemNull
    (shift : DirectShift [] stub back)
    (call : PayloadCall [] 0 x stub)
    (h : ItemSignatureHeader hash [] key array 0 address s t z out y)
    (cap : AtCapacity [] 0 y x) :
    ∃ done, AtPayloadEnd [] pushObject back done ∧ HeaderReads y.mem done.mem := by
  have writer := shift.writer call (by decide)
  have frame : Scan.Framed y.mem back.mem (builderSP - 8) 8 := by
    intro a n gap
    rw [shift.mem, call.mem, gap.read_store, cap.mem]
  obtain ⟨stored, head⟩ := h.ready.header
  have size : readLE back.mem (pushObject + 28) 4 = word 1 :=
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans stored
  have code := Eval.preserve (cap.trace.trans call.trace) h.image h.marker.start.start.exec
  rw [← shift.mem] at code
  obtain ⟨_, done, trace, pc, tls, mem, rsp, obj⟩ :=
    Eval.Signature.countEmpty (f := back.flags) (fs := back.fsBase)
      code h.marker.start.start.exec writer.target.1 writer.source.1 writer.source.2.1
      (by simpa using writer.source.2.2) size (readable (by decide))
      (writable (by decide) (by decide))
  rw [← writer.pc] at trace
  have path : CheckedTrace permissions back done := trace
  refine ⟨done, ⟨path, pc, ⟨rsp.trans writer.frame.1, tls.trans writer.frame.2⟩,
    obj, path.direction.trans writer.direction, .inl ⟨?_, by decide, rfl⟩, ?_⟩, ?_⟩
  · rw [mem, ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  · change Core.ScriptRange done.mem pushObject (pushObject + word 1) [0]
    change Core.ScriptRange y.mem pushObject (pushObject + word 1) [0] at head
    apply head.after
    intro i hi
    have gap : DisjointRead (pushObject + 28) 4 pushObject 1 :=
      separate (by decide) (by decide) (by decide)
    have later : Scan.Framed back.mem done.mem (pushObject + 28) 4 := by
      intro a n away
      rw [mem, away.read_store]
    exact (later.byte gap hi).trans (frame.byte
      (separate (by decide) (by decide) (by decide) :
        DisjointRead (builderSP - 8) 8 pushObject 1) hi)
  intro a n scratch script
  rw [mem]
  exact ((script.storeField 28 4 (by decide)).read_store _ _).trans
    (frame _ _ (scratch.storeField 64 8 (by decide)))

/-- The slot of an empty signature is null, so both short forms end
with the complete push in the inline buffer. -/
theorem fillItem
    (shift : DirectShift signature stub back)
    (call : PayloadCall signature ptr x stub)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) (short : signature.length ≤ 27) :
    ∃ done, AtPayloadEnd signature pushObject back done ∧ HeaderReads y.mem done.mem := by
  by_cases none : signature = []
  · subst none
    obtain rfl := h.stack.storage.2.1.null ptr (by simp)
    exact fillItemNull shift call h cap
  exact fillItemInline shift call h cap (List.length_pos_iff.mpr none) short

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
