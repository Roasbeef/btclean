import BtcLean.Impl.ISA.X86.VerifyNullFirstMarker
import BtcLean.Impl.ISA.X86.VerifySavedPairHeaderStart

/-!
  # The direct signature push header

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The direct push reaches the payload check with exactly one encoded length byte.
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

/-- The checked route starting at the first marker preserves the resolved
slot and reaches the exact zero-count response at the given link. -/
theorem VectorSignatureMarker.shift
    (h : VectorSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (path : CheckedTrace permissions out stub)
    (pc : stub.pc = coreAMD64MemmovePLTBase)
    (top : stub.regs 4 = slot) (align : slot.toNat % 16 = 8)
    (access : UserSpan permissions.readable slot 8)
    (saved : readLE stub.mem slot 8 = link) (low : link.toNat < 2 ^ 47)
    (source : stub.regs 6 = src) (target : stub.regs 7 = dst)
    (read : UserSpan permissions.readable src 1)
    (write : UserSpan permissions.writable dst 1) (len : stub.regs 2 = 0) :
    ∃ back, BuilderShift slot link src dst stub back := by
  have supply : Supply out.mem (issued out.mem) := ⟨rfl, h.source.memmove size⟩
  have load := (supply.path path).2
  exact BuilderShift.ofResolved load (path.direction.trans h.returned.direction)
    pc top align access saved low source target read write len

/-- The retained operands give the measured signature bounds, count
one and the thread base required for both length encodings. -/
theorem VectorSignatureMarker.bounds
    (h : VectorSignatureMarker hash signature key array ptr address s t z out) :
    UserSpan permissions.readable array 16 ∧
      readLE out.mem array 8 = ptr ∧
      readLE out.mem (array + 8) 8 = ptr + word signature.length ∧
      readLE out.mem (pushObject + 28) 4 = 1 ∧ out.fsBase = 0x6000 := by
  have read := h.start.start.operand.1
  rw [h.start.start.arg] at read
  have slot : Core.Output.Holds out.mem array ptr (ptr + word signature.length) signature := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  exact ⟨by simpa using read.field 0 16 (by decide), slot.1.1, slot.1.2.1,
    (h.start.installed h.returned).1,
    h.returned.tls.trans (h.start.called.tls.trans h.start.start.path.tls)⟩

/-- The byte in the active script equals the independent header's head. -/
theorem VectorSignatureMarker.first
    (h : VectorSignatureMarker hash signature key array ptr address s t z out) :
    (Spend.signatureHeader signature).head? = some (UInt8.ofBitVec (out.mem pushObject)) := by
  obtain ⟨op, extra, view, bytes, _⟩ := h.marker
  have eq : out.mem pushObject = op.toBitVec := by
    simpa [word, pushObject] using view.contents 0 (by simp)
  rw [bytes, eq]
  rfl

/-- The direct marker needs no further length bytes or transfers. -/
theorem VectorSignatureMarker.short
    (h : VectorSignatureMarker hash signature key array ptr address s t z out)
    (short : signature.length ≤ 75) :
    BeforePayload signature array out out := by
  refine ⟨by simp [HeaderPath, short], ?_, h.bounds.2.2.2.2, h.returned.top,
    h.args, fun _ _ _ _ => rfl, ?_, h.returned.direction⟩
  · rw [h.returned.pc, continuation, ite_eq_left (by omega)]
  obtain ⟨op, extra, view, header, _⟩ := h.marker
  rw [Spend.signatureHeader_eq (by omega), ite_eq_left short] at header
  rw [HeaderBytes, Spend.signatureHeader_eq (by omega), ite_eq_left short]
  rw [← (List.cons.inj header).1] at view
  exact ⟨h.bounds.2.2.2.1, view⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
