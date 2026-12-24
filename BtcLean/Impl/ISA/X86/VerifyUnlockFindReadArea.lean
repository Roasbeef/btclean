import BtcLean.Impl.ISA.X86.EvalDeletionAgain
import BtcLean.Impl.ISA.X86.VerifyUnlockFindDecision

/-!
  # The concrete null reader in FindAndDelete

  The iterator and opcode are adjacent but distinct. The 88-byte
  child frame sits below the saved link. Both the end pointer and
  the script bytes come from the caller's original 25-byte object.

  Checked claims:
  * The reached script range, guard, link and mapped reader are clear.
  * Every load and store of the null reader is permitted.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Impl.ISA.TokenizerImages

/-- The two reference arguments and the child frame for GetScriptOp. -/
def findArea : Core.Area := ⟨findScratch, findSP + 72, findSP + 68⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader entry covers the actual unconsumed suffix, including
the empty suffix. Neither reference overlaps its code or input bytes. -/
theorem FindObjects.reader (input : FindObjects hash signature buffer m)
    (size : hash.length = 20) (limit : i ≤ 25)
    (pos : readLE m (findSP + 72) 8 = lockAt i) :
    findArea.Entry 88 coreAMD64GetOpBase coreAMD64GetOp m (lockAt i) (scriptCode + 25)
      ((Script.payToPubKeyHashScript hash).drop i) := by
  have code : Mapped coreAMD64GetOpBase coreAMD64GetOp m :=
    (input.source.inputs (off := 0) (n := 1) size (by decide) (by decide)).2.1.code
  have len := Spend.keyHashLength size
  have tail := input.script.drop (show i ≤ (Script.payToPubKeyHashScript hash).length by omega)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, code, ?_, tail, pos⟩
  all_goals try exact separate (by decide) (by decide +kernel) (by decide +kernel)
  rw [List.length_drop, len]
  have addr : (lockAt i).toNat = 0x27510 + i := by
    simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  have clear (a : Word) (k : Nat) (low : a.toNat + k ≤ 0x27510) :
      DisjointRead a k (lockAt i) (25 - i) :=
    separate (by omega) (by omega) (Or.inl (by omega))
  exact ⟨clear _ _ (by decide), clear _ _ (by decide), clear _ _ (by decide)⟩

omit supplied in
/-- The whole suffix and the reader frame have the widths required
by the checked token parser and its return. -/
theorem findAccess (limit : i + n ≤ 25) :
    UserSpan permissions.executable coreAMD64GetOpBase coreAMD64GetOp.size ∧
    UserSpan permissions.readable findScratch 96 ∧
    UserSpan permissions.writable findScratch 88 ∧
    GetOp.ParseAccess permissions findArea (lockAt i) n := by
  refine ⟨executable (by decide) (by decide +kernel), readable (by decide),
    writable (by decide) (by decide), ⟨readable ?_, readable (by decide),
      writable (by decide) (by decide), writable (by decide) (by decide)⟩⟩
  simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
    word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
