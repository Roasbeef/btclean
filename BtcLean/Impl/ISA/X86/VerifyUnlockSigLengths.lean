import BtcLean.Impl.ISA.X86.VerifyUnlockSigProgress

/-!
  # Reading the direct and two-byte length headers

  The linked word store is little-endian. The signature is at most
  520 bytes, so the measured 64-bit difference retains the entire
  length and both stored bytes agree with the independent encoding.

  Checked claims:
  * The direct marker is already the complete header.
  * The two-byte path writes a count of three and two little-endian bytes.
  * The new link and stores preserve all reads outside their frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The direct marker needs no further length bytes or transfers. -/
theorem SignatureMarker.short
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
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

/-- The direct two-byte path has only the pushed link, the new count
and the word at byte one as memory effects. -/
def wideLength (m : Memory) (n : Nat) : Memory :=
  withLength (storeLE 8 m (builderSP - 8) (coreAMD64BuildSignatureScriptBase + 677))
    pushObject n

omit supplied in
/-- The three stores preserve reads outside the builder scratch
and the direct script. -/
theorem wideLength_frame (m : Memory) (n : Nat) : HeaderReads m (wideLength m n) := by
  intro a k stack obj
  have slot : DisjointRead (builderSP - 8) 8 a k := stack.storeField 64 8 (by decide)
  have field : DisjointRead (pushObject + 1) 2 a k := obj.storeField 1 2 (by decide)
  have count : DisjointRead (pushObject + 28) 4 a k := obj.storeField 28 4 (by decide)
  rw [wideLength, withLength, field.read_store, count.read_store, slot.read_store]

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
theorem SignatureMarker.wideBytes
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
