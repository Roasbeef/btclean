import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthObject
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthReturn

/-!
  # Memory across the RV64 header copy

  The destination sits above the entire caller frame and all statics.
  The fresh buffer holds the old header before the pointer is installed.

  Checked claims:
  * The header copy preserves the image and all saved words.
  * The complete header resides at the start of the fresh allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap : Nat} {a : Word}

/-- A write in the signature buffer cannot disturb any interval
ending before that allocation. -/
theorem bufferGap (small : width ≤ 784) (low : a.toNat + n ≤ signatureBuffer.toNat) :
    DisjointRead signatureBuffer width a n := by
  have hi : signatureBuffer.toNat = 0x4600000 := rfl
  exact away (by omega)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Writes inside the first allocation leave the original static
bytes, linkage cells and script untouched. -/
theorem ScriptImage.buffer (h : ScriptImage script m) (frame : Framed m heap signatureBuffer width)
    (small : width ≤ 784) : ScriptImage script heap := by
  intro p hp
  refine Eq.trans ?_ (h p hp)
  have gap : DisjointRead signatureBuffer width p 1 :=
    bufferGap small (by
      change p.toNat + 1 ≤ 0x4600000
      have := hp.2.1
      omega)
  simpa [word] using frame.byte gap (by decide : 0 < 1)

omit supplied in
/-- Every slot saved by the growth routine is below the header copy. -/
theorem InsertSaved.buffer (h : InsertSaved r m) (frame : Framed m heap signatureBuffer width)
    (few : width ≤ 3) : InsertSaved r heap := by
  unfold Framed at frame
  have small : width ≤ 784 := by omega
  simpa (disch := exact bufferGap small (by decide)) only [InsertSaved, frame] using h

omit supplied in
/-- The copied bytes are the original header and its end pointer is
exactly the first payload cursor in the fresh allocation. -/
theorem AfterMemcpy.header {bytes : List UInt8}
    (h : AfterMemcpy s.regs bytes.length cap t u)
    (saved : t.mem = growthSave s.mem s.regs)
    (old : InlineHeader s.mem bytes) (few : bytes.length ≤ 3) :
    Core.ScriptRange u.mem signatureBuffer (signatureBuffer + word bytes.length) bytes := by
  have frame : Framed s.mem t.mem insertFrame 64 := saved.symm ▸ growthSave_frame _ _
  have high : signatureBuffer.toNat = 0x4600000 := rfl
  have low : pushObject.toNat = 30152 := rfl
  have addr : insertFrame.toNat = 29872 := rfl
  have gap : DisjointRead insertFrame 64 pushObject bytes.length := away (by omega)
  refine ⟨?_, old.2.bound, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  rw [h.copied.2 i hi, frame.byte gap hi]
  exact old.2.contents i hi

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
