import BtcLean.Impl.ISA.X86.VerifyItemFirstMarker
import BtcLean.Impl.ISA.X86.VerifyUnlockSigLengths
import BtcLean.Impl.ISA.X86.VerifyUnlockSigSecond
import BtcLean.Impl.ISA.X86.VerifySavedPairHeaderStart

/-!
  # Measuring the signature header in the flagged call with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The measured marker and payload length give the direct header.
  * The second insertion reaches the exact shift and return word.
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
theorem ItemSignatureMarker.shift
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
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
theorem ItemSignatureMarker.bounds
    (h : ItemSignatureMarker hash signature key array ptr address s t z out) :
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
theorem ItemSignatureMarker.first
    (h : ItemSignatureMarker hash signature key array ptr address s t z out) :
    (Spend.signatureHeader signature).head? = some (UInt8.ofBitVec (out.mem pushObject)) := by
  obtain ⟨op, extra, view, bytes, _⟩ := h.marker
  have eq : out.mem pushObject = op.toBitVec := by
    simpa [word, pushObject] using view.contents 0 (by simp)
  rw [bytes, eq]
  rfl

/-- The direct marker needs no further length bytes or transfers. -/
theorem ItemSignatureMarker.short
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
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

/-- The two middle bounds select and execute the call at +358 from
the measured first insertion return. -/
theorem ItemSignatureMarker.second
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    ∃ x, SecondSite signature.length array out x := by
  have pc : out.pc = coreAMD64BuildSignatureScriptBase + 317 := by
    rw [h.returned.pc, continuation, ite_eq_right (by omega), ite_eq_left hi]
  obtain ⟨slot, begin, last, count, fs⟩ := h.bounds
  have gap : DisjointRead (builderSP + 5) 1 (pushObject + 28) 4 :=
    separate (by decide) (by decide) (by decide)
  obtain ⟨_, x, steps, target, tls, mem, top, obj, arr, dst, pos, ref⟩ :=
    Eval.Signature.secondCall (f := out.flags) (fs := out.fsBase) (script := pushObject) h.image
      h.start.start.exec h.returned.top h.args.1 h.args.2 slot begin last count
      (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) gap
  rw [← pc] at steps
  refine ⟨x, steps, target, tls.trans fs, top, ⟨obj, arr⟩, dst, ⟨pos, ref⟩, mem, ?_⟩
  rw [mem, Eval.Signature.secondSaved,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    gap.read_store, count]

/-- The second insertion reaches a zero-byte move from byte one to
byte two, preserving the marker and length argument. -/
theorem ItemSignatureMarker.secondShift
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (atCall : SecondSite signature.length array out x) :
    ∃ stub, CheckedTrace permissions x stub ∧ AtShift insertSP 1 x stub := by
  have ex := h.start.arguments.2.1
  exact request (sp := insertSP) (n := 1)
    (Eval.preserve atCall.trace (h.source.insertCode size) ex)
    ex atCall.pc atCall.top (writable (by decide) (by decide)) (writable (by decide) (by decide))
    (by rw [atCall.ref.1, atCall.dst]; rfl) (by decide)
    (by rw [atCall.dst]; exact atCall.count)
    (by rw [atCall.dst]; exact readable (by decide))
    (by rw [atCall.tls]; exact readable (by decide))
    (by rw [atCall.dst]; exact separate (by decide) (by decide) (by decide))
    (by rw [atCall.tls]; exact separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
