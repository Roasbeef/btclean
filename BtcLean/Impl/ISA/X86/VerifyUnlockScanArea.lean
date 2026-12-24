import BtcLean.Impl.ISA.X86.VerifyUnlockScanCode

/-!
  # The selected reader's entry and memory permissions

  Both passes use the same child frame with the iterator and
  opcode references inside the signing frame.

  Checked claims:
  * The original selected program supplies the precise unconsumed
    suffix, including the empty suffix, and safe reader arguments.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

/-- The reader uses an 88-byte child frame below its link and two
independent references in the caller's local storage. -/
def scanArea : Core.Area := ⟨hashSP - 96, hashSP + 168, hashSP + 156⟩

/-- All parser reads and writes on this suffix are permitted. -/
theorem scanAccess (limit : pos + n ≤ 25) :
    UserSpan permissions.readable scanArea.sp 96 ∧
    UserSpan permissions.writable scanArea.sp 88 ∧
    GetOp.ParseAccess permissions scanArea (lockAt pos) n := by
  refine ⟨readable (by decide), writable (by decide) (by decide),
    ⟨readable ?_, readable (by decide), writable (by decide) (by decide),
      writable (by decide) (by decide)⟩⟩
  simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
    word, BitVec.toNat_ofNat]
  omega

/-- At any active or exhausted cursor the reader sees the exact suffix
of the signing script with the original mapped reader code. -/
theorem InputSource.scanEntry (h : InputSource body i coin hash signature m)
    (bound : pos ≤ (Spend.keyHashCode hash signature).length)
    (atPos : readLE m (hashSP + 168) 8 = lockAt pos) :
    let code := Spend.keyHashCode hash signature
    scanArea.Entry 88 coreAMD64GetOpBase coreAMD64GetOp m (lockAt pos)
      (scriptCode + word code.length) (code.drop pos) := by
  intro code
  change pos ≤ code.length at bound
  have len : code.length ≤ 25 := by
    have lengths := h.inlineCode.2.1
    dsimp only [code]
    omega
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, h.reader.1, ?_, h.script.drop bound, atPos⟩
  all_goals try exact separate (by decide) (by decide +kernel) (by decide +kernel)
  rw [List.length_drop]
  have addr : (lockAt pos).toNat = 0x27510 + pos := by
    simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  have clear (a : Word) (k : Nat) (low : a.toNat + k ≤ 0x27510) :
      DisjointRead a k (lockAt pos) (code.length - pos) :=
    separate (by omega) (by omega) (Or.inl (by omega))
  exact ⟨clear _ _ (by decide), clear _ _ (by decide), clear _ _ (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
