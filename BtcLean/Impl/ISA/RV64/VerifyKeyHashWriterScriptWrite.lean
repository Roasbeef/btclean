import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptScanned

/-!
  # The RV64 script payload call

  Once both scans have ended, Core subtracts the saved script
  start from the final iterator. A four- or twenty-five-byte
  script cannot take the empty-payload path.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The branch selects one SHA write from the original inline script.
  * The subtraction returns the full processed length.
  * The receiver, caller scratch and script slice are disjoint.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- A nonempty inline script has a different end pointer and the
signed word subtraction recovers its full length. -/
theorem scanDistance (bound : 0 < n ∧ n ≤ 25) :
    lockAt n ≠ checkFrame + 56 ∧
      ((lockAt n - (checkFrame + 56)).truncate 32).signExtend 64 = word n := by
  have loc := lockAt_toNat bound.2
  constructor
  · intro eq
    rw [eq, show (checkFrame + 56).toNat = 30120 from rfl] at loc
    omega
  rw [lockAt, BitVec.add_comm, BitVec.add_sub_cancel, Tokenizer.extend_small (by omega)]

/-- Every possible signing script fits in the readable part of
the checker frame above the signing receiver and its scratch. -/
theorem scanSlice (bound : n ≤ 25) : Slice (lockAt 0) n := by
  have start := lockAt_toNat (show 0 ≤ 25 by decide)
  have high : DisjointRead context 104 (lockAt 0) 25 := away (by decide)
  have low : DisjointRead 0x7000 (hashFrame.toNat - 0x7000) (lockAt 0) 25 := away (by decide)
  exact ⟨readable (by omega), by simpa using high.field 0 n (by omega),
    by simpa using low.field 0 n (by omega)⟩

/-- The exhausted second reader supplies the exact pointer
difference to the original SHA writer. -/
theorem scanWriteAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : 0 < n ∧ n ≤ 25)
    (iter : readLE m (hashFrame + 168) 8 = lockAt n) :
    CheckedArrives permissions ⟨scanExit true, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 548 ∧
      t.regs 10 = context ∧ t.regs 11 = lockAt 0 ∧ t.regs 12 = word n ∧
      InputRegs q i j t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have extent : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  obtain ⟨ne, width⟩ := scanDistance bound
  simp only [scanExit, ↓reduceIte]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  erw [length]
  rw [Tokenizer.extend_small (by omega), ite_eq_right (by simp [extent]; omega)]
  rv_window mapped ex
  rw [obj, first, growthLow (by omega), ite_eq_right (by simpa [lockAt] using ne)]
  rv_window mapped ex
  rw [top, first]
  refine ⟨access (by decide), ?_⟩
  rw [iter, width]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanWrite
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : 0 < n ∧ n ≤ 25)
    (iter : readLE m (hashFrame + 168) 8 = lockAt n) :
    CheckedArrives permissions ⟨scanExit true, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 548 ∧
      t.regs 10 = context ∧ t.regs 11 = lockAt 0 ∧ t.regs 12 = word n ∧
      InputRegs q i i t.regs ∧ t.mem = m) :=
  scanWriteAt mapped ex regs live length bound iter

/-- The script write returns straight to the common sequence load. -/
theorem scanReturnAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 548, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 656 ∧ InputRegs q i j t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, regs, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanReturn
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 548, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 656 ∧ InputRegs q i i t.regs ∧ t.mem = m) :=
  scanReturnAt mapped ex regs

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
