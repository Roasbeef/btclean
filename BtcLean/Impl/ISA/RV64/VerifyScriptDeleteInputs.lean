import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteState

/-!
  # The inputs of FindAndDelete

  The scan reads the linked image, the script code and the encoded
  signature. It writes only its own frame and its result buffer.

  Checked claims:
  * Writes to the scan's frame and result buffer preserve all of its inputs.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch DeleteLive ScriptImage StoredCode codeObject codeBuffer
  codeData codeCount PatternAt patternData)
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q a : Nat → Word} {m heap : Memory} {size idx len n removed cursor : Nat}
  {script code pattern kept : List UInt8} {data : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Everything the scan reads but never writes. The program being
executed and the script code to be scanned need not be the same bytes. -/
structure Inputs (script code pattern : List UInt8) (data : Word) (m : Memory) : Prop where
  /-- The linked functions and relocation cells are present. -/
  image : ScriptImage script m
  /-- The interpreter's limit applies to the executed program. -/
  size : script.length ≤ 10000
  /-- The caller's guard is in place. -/
  guard : readLE m 0x6028 8 = 0xc0ffee
  /-- The first argument holds the script code. -/
  code : StoredCode code m
  /-- The second argument describes the encoded signature. -/
  count : PatternAt m data pattern.length
  /-- The second argument holds the encoded signature. -/
  push : Core.ScriptRange m data (data + word pattern.length) pattern

omit supplied in
/-- Agreeing reads give equal bytes outside both written regions. -/
theorem Reads.byte (same : Reads m heap) {b : Word} (frame : DisjointRead deleteScratch 336 b 1)
    (buffer : DisjointRead resultBuffer 15000 b 1) : heap b = m b :=
  KeyHash.byte_of_read (same b 1 frame buffer)

/-- The scan's own writes preserve all its inputs. -/
theorem Inputs.after (h : Inputs script code pattern data m) (same : Reads m heap) :
    Inputs script code pattern data heap := by
  obtain ⟨loaded, size, guard, stored, ⟨pos, bound, count, base, ptr⟩, push⟩ := h
  have low : deleteScratch.toNat = 29728 := rfl
  have high : resultBuffer.toNat = 0x4800000 := rfl
  have limit := stored.bound
  refine ⟨?_, size, (same _ _ (away (by decide)) (away (by decide))).trans guard, ?_,
    ⟨pos, bound, (same _ _ (away (by decide)) (away (by decide))).trans count, base, fun gt =>
      (same _ _ (away (by decide)) (away (by decide))).trans (ptr gt)⟩, ?_⟩
  · refine loaded.after fun a ha => ?_
    unfold KeyHash.staticByte at ha
    exact same.byte (away (by omega)) (away (by omega))
  · refine stored.after ⟨same _ _ (away (by decide)) (away (by decide)), fun i k fit => ?_,
      fun large i hi => ?_⟩
    · have at' : (codeObject + word i).toNat = 30120 + i := by
        rw [BitVec.toNat_add, word_toNat (by omega), show codeObject.toNat = 30120 from rfl]
        omega
      exact same _ _ (away (by omega)) (away (by omega))
    have at' : (codeBuffer + word i).toNat = 0x4700000 + i := by
      rw [BitVec.toNat_add, word_toNat (by omega), show codeBuffer.toNat = 0x4700000 from rfl]
      omega
    exact same _ _ (away (by omega)) (away (by omega))
  apply push.after
  intro i hi
  have at' : data.toNat = if pattern.length ≤ 28 then 30152 else 0x4600000 := by
    rw [base]
    unfold patternData
    split <;> decide
  have place : (data + word i).toNat = data.toNat + i := by
    rw [BitVec.toNat_add, word_toNat (by omega)]
    split at at' <;> omega
  exact same.byte (away (by split at at' <;> omega)) (away (by split at at' <;> omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
