import BtcLean.Impl.ISA.X86.VerifyItemHeaderStart
import BtcLean.Impl.ISA.X86.VerifyUnlockSigWide
import BtcLean.Impl.ISA.X86.VerifySavedPairHeaderWide
import BtcLean.Impl.ISA.X86.VerifyItemHeaderMedium

/-!
  # The two length bytes for a large PUSHDATA2 signature with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The wide case sets the count to three and stores the full length.
  * Its shift and return precede the common payload setup.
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

omit supplied in
private theorem lowLength (n : Nat) : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

omit supplied in
private theorem highLength (n : Nat) (bound : n ≤ 520) :
    (word n >>> 8).truncate 8 = (UInt8.ofNat (n / 256)).toBitVec := by
  have div : word n >>> 8 = word (n / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [div, lowLength]

/-- The new count is three and the old marker is followed by both
length bytes in the order prescribed by CScript. -/
theorem ItemSignatureMarker.wideBytes
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (wide : 255 < signature.length) (bound : signature.length ≤ 520) :
    HeaderBytes (wideLength out.mem signature.length) signature := by
  have first := h.first
  have bytes : Spend.signatureHeader signature =
      [77, UInt8.ofNat signature.length, UInt8.ofNat (signature.length / 256)] := by
    rw [Spend.signatureHeader_eq bound, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [bytes, List.head?_cons, Option.some.injEq] at first
  rw [HeaderBytes, bytes]
  refine ⟨?_, ⟨rfl, by simp, ?_⟩⟩
  · rw [wideLength, withLength, DisjointRead.read_store
      (separate (by decide) (by decide) (by decide)), ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change out.mem pushObject = (77 : UInt8).toBitVec
    exact (congrArg UInt8.toBitVec first).symm
  · exact lowLength _
  exact highLength _ bound

/-- The long branch uses the original vector and completes the
two-byte length field by one checked transfer and a word store. -/
theorem ItemSignatureMarker.wide
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (wide : 255 < signature.length) (bound : signature.length ≤ 520) :
    ∃ y, BeforePayload signature array out y := by
  have pc : out.pc = coreAMD64BuildSignatureScriptBase + 429 := by
    rw [h.returned.pc, continuation, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨slot, begin, last, count, fs⟩ := h.bounds
  have ex := h.start.start.exec
  obtain ⟨_, stub, steps, target, tls, mem, top, obj, arr, ptr, len, dest, src, zero⟩ :=
    wideCall (f := out.flags) (fs := out.fsBase) (script := pushObject) h.image ex
      h.returned.top h.args.1 h.args.2 slot begin last count (readable (by decide))
      (writable (by decide) (by decide))
  rw [← pc] at steps
  have path : CheckedTrace permissions out stub := steps
  have saved : readLE stub.mem (builderSP - 8) 8 = coreAMD64BuildSignatureScriptBase + 677 := by
    rw [mem, Scan.read_eight]
  obtain ⟨back, reply⟩ := h.shift size path target top (by decide) (readable (by decide))
    saved (by decide) src dest (readable (by decide)) (writable (by decide) (by decide)) zero
  have code := Eval.preserve path h.image ex
  rw [← reply.mem] at code
  have valid : readLE back.mem (pushObject + 28) 4 = 1 := by
    rw [reply.mem, mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact count
  obtain ⟨resume, rsp, seg, kept⟩ := reply.resumed
  obtain ⟨_, y, run, next, tls', mem', stack, dst, ref⟩ :=
    wideStore (f := back.flags) (fs := back.fsBase) code ex ((kept 3 (by decide)).trans obj)
      ((kept 12 (by decide)).trans ptr) ((kept 13 (by decide)).trans len)
      valid (readable (by decide)) (writable (by decide) (by decide))
  rw [← resume] at run
  have trace : CheckedTrace permissions back y := run
  have writes : y.mem = wideLength out.mem signature.length := by
    rw [mem', reply.mem, mem]
    rfl
  refine ⟨y, ?_, next, tls'.trans (seg.trans (tls.trans fs)), stack.trans rsp,
    ⟨dst, ref.trans ((kept 5 (by decide)).trans arr)⟩, ?_, ?_,
    trace.direction.trans reply.direction⟩
  · rw [HeaderPath, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨stub, back, path, reply, trace⟩
  · rw [writes]
    exact wideLength_frame _ _
  rw [writes]
  exact h.wideBytes wide bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
