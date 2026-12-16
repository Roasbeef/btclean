import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerModeByte

/-!
  # Removing the RV64 signature hash mode

  The checker first commits the full size, then moves the logical end
  back by one byte. The original array retains both the payload and mode.
  The base signature version skips the witness amount check.

  Checked claims:
  * The real end pointer changes twice and now excludes only the mode byte.
  * The byte read from memory is the exact unsigned hash mode.
  * The linked branch reaches the transaction checker fields for version zero.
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

variable {method : UInt8}

/-- The linked checker stores the full end pointer before the shortened one. -/
def takeMode (m : Memory) (n : Nat) : Memory :=
  let stop := signatureBuffer + word n
  store64 (store64 m (deleteFrame + 16) stop) (deleteFrame + 16) (stop + -1)

/-- Only the logical end of the local vector changes. -/
theorem takeMode_frame (m : Memory) (n : Nat) :
    Framed m (takeMode m n) (deleteFrame + 16) 8 := by
  unfold takeMode
  intro p k gap
  exact (gap.read_store ..).trans (gap.read_store ..)

/-- The base-version case reaches the transaction loads with the
original final byte in the mode register and the shorter end installed. -/
theorem checkerTakeMode
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : SignatureLive r q n) (base : r 14 = 0)
    (pos : 0 < n) (bound : n ≤ 520)
    (access : DataAccess permissions.readable (signatureBuffer + word n + -1) 1)
    (last : readLE m (signatureBuffer + word n + -1) 1 = word method.toNat) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 260, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 288 ∧ t.regs 14 = word method.toNat ∧
      SignatureLive r t.regs n ∧ t.mem = takeMode m n) := by
  obtain ⟨liveAt, obj, buf, script, version, len, keyPtr, stop⟩ := held
  have top := liveAt.1
  have outside : DisjointRead (deleteFrame + 16) 8 (signatureBuffer + word n + -1) 1 := by
    have addr : signatureBuffer.toNat = 0x4600000 := rfl
    have slot : (deleteFrame + 16).toNat = 29856 := rfl
    apply away
    rw [slot, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show (-1 : Word).toNat = 2^64 - 1 by decide]
    omega
  rv_window mapped ex
  rv_stores mapped ex as full with [top, stop]
  rw [buf, stop, ite_eq_right (by simpa only [beq_iff_eq] using
    (payloadDistinct signatureBuffer pos bound).symm)]
  rv_window full ex
  rv_stores full ex as short with [top]
  rw [stop]
  refine ⟨access, ?_⟩
  simp only [outside.read_store, last, version, base]
  exact ⟨_, .refl, rfl, rfl, ⟨liveAt, obj, buf, script, version, len, keyPtr, stop⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
