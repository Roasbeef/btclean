import BtcLean.Impl.ISA.X86.VerifyStackReply
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerRelease

/-!
  # The images behind OP_CHECKSIG's last steps on x86-64

  After the signature check the interpreter runs its own code, the sized
  delete stub and the allocator's stub, and reads two constant vectors.

  Checked claims:
  * The caller's memory holds all of them.
  * They stay while the memory above the stack page is intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers)
open KeyHash (flagMemory InputRelease releaseInput)
open StackItems (Items)
open Eval.Checker

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s b c z w : State} {a p q : Word}
  {capacity next k : Nat} {ok : Bool}

/-- The images that the rest of the opcode runs. -/
structure OpcodeCode (m : Memory) : Prop where
  /-- The interpreter itself. -/
  text : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- The sized delete stub. -/
  delete : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete m
  /-- The allocator's stub. -/
  allocator : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew m
  /-- The two constant vectors. -/
  constants : KeyHash.BooleanData m

/-- The interpreter's code is executable. -/
theorem evalEx : UserSpan permissions.executable coreAMD64EvalScriptBase
    coreAMD64EvalScript.size := executable (by decide) (by decide +kernel)

/-- The caller's memory has these images. -/
theorem opcodeCode (m : Memory) (empty : Bool) (small : pk.length ≤ 10000) :
    OpcodeCode (flagMemory m empty sig pk) := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  exact ⟨Core.Legacy.Loader.mapped (i := imageIndex coreAMD64EvalScriptBase) (ordered small)
      rfl (Core.SplitScript.apart (by decide +kernel)),
    Core.Legacy.Loader.mapped (i := imageIndex coreAMD64SizedDeleteBase) (ordered small)
      rfl (Core.SplitScript.apart (by decide +kernel)),
    Core.Legacy.Loader.mapped (i := imageIndex coreAMD64OperatorNewBase) (ordered small)
      rfl (Core.SplitScript.apart (by decide +kernel)), constants m empty small⟩

/-- Memory that agrees above the stack page has the same images. -/
theorem OpcodeCode.after {heap : Memory} (h : OpcodeCode m)
    (same : ∀ a k, 0x50000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000 → readLE heap a k = readLE m a k) :
    OpcodeCode heap := by
  have move {a : Word} {code : Array (BitVec 8)} (old : Mapped a code m)
      (hi : 0x50000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x4000000) : Mapped a code heap :=
    mapped_of_reads old fun i less => same _ _ (by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)
  obtain ⟨text, delete, allocator, ⟨yes, data⟩, no, _⟩ := h
  refine ⟨move text (by decide +kernel), move delete (by decide +kernel),
    move allocator (by decide +kernel), ⟨?_, ?_⟩, ?_, by simp⟩
  · simp (disch := decide) only [Core.Output.Header, same]
    exact yes
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    have eq := same (truthByte + word 0) 1 (by decide)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    exact (by simpa [BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq : heap (truthByte + word 0) = _).trans (data _ hi)
  simp (disch := decide) only [Core.Output.Header, same]
  exact no

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
