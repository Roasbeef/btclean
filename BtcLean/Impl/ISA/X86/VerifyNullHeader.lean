import BtcLean.Impl.ISA.X86.VerifyNullHeaderStart
import BtcLean.Impl.ISA.X86.VerifySavedPairHeader

/-!
  # The measured direct header with a possibly empty signature

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * A direct push reaches the payload check and preserves the original checker frame.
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

variable {n : Nat} {link slot src dst : Word}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The adjacent 25-byte program and its header are disjoint from
the new scratch and output writes. -/
theorem VectorSignatureMarker.keepLocking
    (h : VectorSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (frame : HeaderReads out.mem y.mem) :
    Core.Storage y.mem (helperSP + 48) (helperSP + 48) 25 ∧
      Core.ScriptRange y.mem (helperSP + 48) (helperSP + 73)
        (Script.payToPubKeyHashScript hash) := by
  have below : DisjointRead (insertSP - 8) 80 (helperSP + 48) 32 :=
    separate (by decide) (by decide) (by decide)
  have above : DisjointRead pushObject 32 (helperSP + 48) 32 :=
    separate (by decide) (by decide) (by decide)
  have count : readLE y.mem (helperSP + 48 + 28) 4 =
      readLE out.mem (helperSP + 48 + 28) 4 :=
    frame _ _ (below.field 28 4 (by decide)) (above.field 28 4 (by decide))
  have addr : readLE y.mem (helperSP + 48) 8 = readLE out.mem (helperSP + 48) 8 := by
    simpa using frame _ _ (below.field 0 8 (by decide)) (above.field 0 8 (by decide))
  constructor
  · rw [Core.Storage, count, addr]
    exact h.locking.1
  apply h.locking.2.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have fit : i + 1 ≤ 32 := by omega
  have agree := frame _ _ (below.field i 1 fit) (above.field i 1 fit)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at agree
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) agree

/-- The loader and both live operands remain unchanged outside the
two precisely measured scratch ranges. -/
theorem VectorSignatureMarker.keepInputs
    (h : VectorSignatureMarker hash signature key array ptr address s t z out)
    (frame : HeaderReads out.mem y.mem) :
    NullSource hash y.mem ∧
      ItemStack permissions live y.mem sp array 4 [(ptr, signature), (address, key)] := by
  refine ⟨h.source.after fun a n external => frame _ _
    (external.2.storeField 3728 80 (by decide)) (external.2.storeField 3960 32 (by decide)),
    ?_⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact frame _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))

/-- The completed header is available at the payload setup with all
preceding steps, both original inputs and the locking bytes. -/
structure VectorSignatureHeader (hash signature key : List UInt8) (array ptr address : Word)
    (s t z out y : State) : Prop where
  /-- The first marker belongs to this same signature. -/
  marker : VectorSignatureMarker hash signature key array ptr address s t z out
  /-- The route and header are for its actual length. -/
  ready : BeforePayload signature array out y
  /-- The complete builder remains mapped at payload setup. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript y.mem
  /-- The caller's full locking program is intact. -/
  locking : Core.Storage y.mem (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange y.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash)
  /-- The protected source and the loaded text survive. -/
  source : NullSource hash y.mem
  /-- The same two signature and public key vectors remain live. -/
  stack : ItemStack permissions live y.mem sp array 4 [(ptr, signature), (address, key)]

/-- Direct pushes through 75 bytes reach the payload check with
exactly the one-byte header, including the empty case. -/
theorem VectorSignatureMarker.complete
    (h : VectorSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (short : signature.length ≤ 75) :
    VectorSignatureHeader hash signature key array ptr address s t z out out := by
  have ready := h.short short
  obtain ⟨src, live⟩ := h.keepInputs ready.frame
  exact ⟨h, ready, src.builderCode size, h.keepLocking size ready.frame, src, live⟩

/-- The common site starts with the exact direct count and contiguous
bytes of the independently encoded header and both original vectors. -/
theorem VectorSignatureHeader.payload
    (h : VectorSignatureHeader hash signature key array ptr address s t z out y)
    (bound : signature.length ≤ 520) :
    let bytes := Spend.signatureHeader signature
    y.pc = coreAMD64BuildSignatureScriptBase + 90 ∧
      readLE y.mem (pushObject + 28) 4 = word bytes.length ∧
      Core.Storage y.mem pushObject pushObject bytes.length ∧
      Core.ScriptRange y.mem pushObject (pushObject + word bytes.length) bytes ∧
      Core.Output.Holds y.mem array ptr (ptr + word signature.length) signature ∧
      Core.Output.Holds y.mem (array + 24) address (address + word key.length) key := by
  have fit : (Spend.signatureHeader signature).length ≤ 28 := by
    rw [Spend.signatureHeader_length bound]
    split_ifs <;> decide
  obtain ⟨count, view⟩ := h.ready.header
  exact ⟨h.ready.pc, count, .inl ⟨count, fit, rfl⟩, view,
    by simpa [word] using h.stack.storage.1 0 (by simp), h.stack.storage.1 1 (by simp)⟩

/-- The original signature bounds and the actual completed header
select the inline or external continuation without changing memory. -/
theorem VectorSignatureHeader.capacity
    (h : VectorSignatureHeader hash signature key array ptr address s t z out y)
    (bound : signature.length ≤ 520) : ∃ x, AtCapacity signature ptr y x := by
  obtain ⟨pc, count, _, _, vector, _⟩ := h.payload bound
  have small : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length bound]
    split_ifs <;> decide
  obtain ⟨_, x, trace, dest, tls, mem, top, dst, width, lo, keep, len, hi, total, zero⟩ :=
    payloadSpace (f := y.flags) (fs := y.fsBase) h.image h.marker.start.start.exec
      h.ready.args.1 h.ready.args.2 h.marker.bounds.1 vector.1.1 vector.1.2.1
      count (readable (by decide)) small bound
  rw [← pc] at trace
  rw [← List.length_append, ← Spend.signaturePush bound] at total dest
  refine ⟨x, trace, ?_, mem, tls.trans h.ready.tls, top.trans h.ready.top, dst,
    ⟨width, keep⟩, ⟨lo, len, hi⟩, total, zero⟩
  have direct := not_congr (Spend.signatureGrowth bound)
  simp only [not_lt] at direct
  simp only [dest, direct]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
