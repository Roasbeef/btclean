import BtcLean.Impl.ISA.X86.VerifyUnlockSigSlots

/-!
  # The exact two-byte PUSHDATA1 header

  The helper does not copy the signature payload here. The count
  becomes two, the first marker survives and the length byte comes
  from the original measured difference.

  Checked claims:
  * The script has direct size two with the original marker at byte zero.
  * Its complete bytes are the canonical signature header.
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

/-- The second field has a direct count of two, a preserved first
marker and the low measured byte in the next position. -/
theorem SecondSite.stored (site : SecondSite n array out x) (st : AtShift insertSP 1 x stub) :
    readLE (secondField x) (pushObject + 28) 4 = 2 ∧
      secondField x pushObject = out.mem pushObject ∧
      secondField x (pushObject + 1) = (UInt8.ofNat n).toBitVec := by
  have first := AtShift.frame st pushObject 1 (separate (by decide) (by decide) (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte, site.mem, Eval.Signature.secondSaved] at first
  have same : stub.mem pushObject = out.mem pushObject := by
    have low := congrArg (BitVec.truncate 8) first
    simpa [BitVec.zeroExtend, BitVec.truncate, storeLE, builderSP, helperSP, pushObject,
      VerifyWitness.sp] using low
  have len := AtShift.frame st (builderSP + 5) 1 (separate (by decide) (by decide) (by decide))
  rw [site.mem, Eval.Signature.secondSaved,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide))] at len
  rw [secondField, ← st.mem, placed]
  refine ⟨?_, same, ?_⟩
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  rw [len, Btcd.RiscV.readByte]
  change (((word n).truncate 8).zeroExtend 64).truncate 8 = _
  have low : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
    rfl
  simpa [BitVec.zeroExtend, BitVec.truncate] using low

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For lengths 76 through 255 the completed inline script consists of
OP_PUSHDATA1 followed by the unsigned signature length. -/
theorem SignatureMarker.mediumBytes
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (site : SecondSite signature.length array out x) (st : AtShift insertSP 1 x stub)
    (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    HeaderBytes (secondField x) signature := by
  have bytes : Spend.signatureHeader signature = [76, UInt8.ofNat signature.length] := by
    rw [Spend.signatureHeader_eq (by omega), ite_eq_right (by omega), ite_eq_left hi]
  have first := h.first
  rw [bytes, List.head?_cons, Option.some.injEq] at first
  obtain ⟨count, marker, len⟩ := site.stored st
  rw [HeaderBytes, bytes]
  refine ⟨count, ⟨rfl, by simp, ?_⟩⟩
  intro i small
  have cases : i = 0 ∨ i = 1 := by simp at small; omega
  rcases cases with rfl | rfl
  · exact marker.trans (congrArg UInt8.toBitVec first).symm
  exact len

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
