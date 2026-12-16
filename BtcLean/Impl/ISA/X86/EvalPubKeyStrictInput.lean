import BtcLean.Impl.ISA.X86.EvalPubKeyShortInput
import BtcLean.Impl.ISA.Core.SecpStrictFields

/-!
  # Both measured strict DER payloads

  The field offsets and contents come from the original input,
  without range assumptions on either scalar.

  Checked claims:
  * All three headers and payloads in the original input agree
    with the independent strict encoding.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)
set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data sp : Word} {a b body : List UInt8} {x y : Nat}

open private shortWord from BtcLean.Impl.ISA.X86.EvalPubKeyShortInput

/-- Strict framing determines both original payload ranges even
when the corresponding scalar will be rejected. -/
theorem FieldAt.strict (h : FieldAt m data body) (pair : StrictFields body a b x y) :
    ShortInput m data a b x y := by
  rw [pair.bytes] at h
  obtain ⟨pre, r⟩ := FieldAt.append.mp h
  obtain ⟨pre, second⟩ := FieldAt.append.mp pre
  obtain ⟨header, l⟩ := FieldAt.append.mp pre
  have size : (shortContent a x).length = x + a.length := by simp [shortContent]
  simp only [List.length_append, size, List.length_cons, List.length_nil] at second r
  rw [show 4 + (x + a.length) + 2 = 6 + (x + a.length) by omega] at r
  have fit := pair.fit
  refine ⟨?_, ?_, l, r⟩
  · have first := header 0 (by simp)
    rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at first
    simp only [Btcd.RiscV.readByte]
    exact ⟨congrArg (BitVec.zeroExtend 64) first,
      (congrArg (BitVec.zeroExtend 64) (header 1 (by simp))).trans (shortWord fit),
      congrArg (BitVec.zeroExtend 64) (header 2 (by simp)),
      (congrArg (BitVec.zeroExtend 64) (header 3 (by simp))).trans (shortWord (by omega))⟩
  have next := second 0 (by simp)
  have last := second 1 (by simp)
  rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at next
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add,
    show 4 + (x + a.length) + 1 = 5 + (x + a.length) by omega] at last
  simp only [Btcd.RiscV.readByte]
  exact ⟨congrArg (BitVec.zeroExtend 64) next,
    (congrArg (BitVec.zeroExtend 64) last).trans (shortWord (by omega))⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
