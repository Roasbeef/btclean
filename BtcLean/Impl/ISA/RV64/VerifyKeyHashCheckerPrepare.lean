import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerReach

/-!
  # Preparing the RV64 signature vector

  The vector capacity ends at the byte following the original hash
  mode. Both begin and end initially point at the allocation. One byte
  uses an inline copy. Longer signatures use the resolved move stub.

  Checked claims:
  * The linked checker stores the three pointers using the reloaded count.
  * The branch distinguishes exactly one byte from every longer signature.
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
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

/-- The local vector is empty and its capacity matches the complete
signature length, including the hash mode byte. -/
def prepareSignature (m : Memory) (n : Nat) : Memory :=
  let m := store64 m (deleteFrame + 24) (signatureBuffer + word n)
  let m := store64 m (deleteFrame + 8) signatureBuffer
  store64 m (deleteFrame + 16) signatureBuffer

/-- The old vector header register now holds the new allocation and
the last pointer is just past the bytes that the copy will write. -/
def SignatureLive (r q : Nat → Word) (n : Nat) : Prop :=
  CheckerLive r q ∧ q 8 = r 10 ∧ q 9 = signatureBuffer ∧ q 19 = r 13 ∧ q 18 = r 14 ∧
    q 21 = word n ∧ q 22 = checkedKey ∧ q 23 = signatureBuffer + word n

/-- Installation of the three pointers writes only the low 32 frame bytes. -/
theorem prepareSignature_frame (m : Memory) (n : Nat) :
    Framed m (prepareSignature m n) deleteFrame 32 := by
  unfold prepareSignature
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The reloaded bounds determine both the pending copy and its
branch, with the empty destination already installed in the frame. -/
theorem checkerPrepare
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerHeld r q) (header : SignatureHeader m (q 9) ptr n)
    (dest : q 10 = signatureBuffer) (len : q 21 = word n)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 224, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + (if n = 1 then 460 else 252) ∧
      t.regs 10 = signatureBuffer ∧ t.regs 11 = ptr ∧ t.regs 12 = word n ∧
      t.regs 15 = 1 ∧ SignatureLive r t.regs n ∧ t.mem = prepareSignature m n) := by
  obtain ⟨first, last, lo, hi⟩ := header
  obtain ⟨liveAt, obj, _, script, ver, keyPtr⟩ := held
  have top := liveAt.1
  rv_window mapped ex
  refine ⟨lo, hi, ?_⟩
  erw [first, last]
  rv_stores mapped ex as cap with [top, dest, len]
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel, dest]
  have short : (word n).toInt ≤ (1 : Word).toInt ↔ n = 1 := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  refine ⟨_, .refl, ?_, dest, rfl, rfl, rfl,
    ⟨liveAt, obj, rfl, script, ver, len, keyPtr, rfl⟩, rfl⟩
  by_cases one : n = 1
  · rw [ite_eq_left (decide_eq_true (short.mpr one)), ite_eq_left one]
    rfl
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, short] using one), ite_eq_right one]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
