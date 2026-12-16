import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInit
import BtcLean.Impl.ISA.Core.LegacyVersion

/-!
  # The RV64 signature hash writes the original transaction version

  The load sign-extends the 32-bit version. The store takes the
  low 32 bits back to the local buffer. The hash writer then reads
  exactly four bytes from that buffer.

  Checked claims:
  * The first Write call uses the initialized receiver, local version
    and length four, and saves the ANYONECANPAY bit separately.
  * The bytes at the actual pointer equal the signing preimage prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

/-- The transaction word is copied to a four-byte local at offset 140. -/
def versionPtr : Word := hashFrame + 140

/-- The caller tests only bit seven when selecting its input count. -/
def mask (method : UInt8) : Word := word method.toNat &&& 128

/-- The two stores save the input-selection bit and the version word. -/
def versionMem (m : Memory) (method : UInt8) : Memory :=
  let v := ((readLE m (transaction + 48) 4).truncate 32).signExtend 64
  storeLE 4 (store64 m (hashFrame + 16) (mask method)) versionPtr v

/-- The first call after the constructor passes the local copy of
the version, the saved receiver and exactly four bytes. -/
theorem versionCall {method : UInt8}
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context) (tx : r 21 = transaction)
    (mode : readLE m (hashFrame + 48) 8 = word method.toNat) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 228, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 254 ∧
      t.regs 10 = context ∧ t.regs 11 = versionPtr ∧ t.regs 12 = 4 ∧
      t.regs 19 = mask method ∧ (∀ j, j ∉ [1, 10, 11, 12, 14, 15, 19] → t.regs j = r j) ∧
      t.mem = versionMem m method) := by
  rv_window mapped ex
  rw [top, tx, ctx, mode]
  have readableVersion : DataAccess permissions.readable (transaction + 48) 4 := by
    refine ⟨by decide, EngineWitness.interval (by decide) fun _ lo hi => ?_⟩
    exact .inr (.inr ⟨Nat.le_trans (by decide) lo, Nat.le_trans hi (by decide)⟩)
  refine ⟨access (by decide), readableVersion, ?_⟩
  rv_stores mapped ex as written with [top, ctx]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

private theorem narrow (m : Memory) (a : Word) :
    ((readLE m a 4).truncate 32).zeroExtend 64 = readLE m a 4 := by
  simp only [readLE]
  bv_decide

/-- Copying the loaded 32-bit version to the local preserves every
byte, even when the version has its sign bit set. -/
theorem version_copy (m : Memory) (method : UInt8) :
    readLE (versionMem m method) versionPtr 4 = readLE m (transaction + 48) 4 := by
  rw [← narrow (versionMem m method), versionMem, readLE_store32]
  have low (v : BitVec 32) : (v.signExtend 64).truncate 32 = v := by bv_decide
  rw [low, narrow]

/-- The first measured slice is the original four-byte version in
the independently serialized signing preimage. -/
theorem version_argument {body : TxBody} (header : HeaderAt m body)
    (method : UInt8) (i : Nat) (code : List UInt8) :
    ShaReply.argument (versionMem m method) versionPtr 4 =
      (Script.Sighash.legacyPreimage code body i method.toUInt32).take 4 :=
  header.version_copy (version_copy m method) code i method.toUInt32

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
