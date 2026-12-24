import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptScanned

/-!
  # The RV64 script payload call

  Once both scans have ended, Core subtracts the saved script
  start from the final iterator. A nonempty script cannot take
  the empty-payload path.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The branch selects one SHA write from the original script.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- A nonempty script has a different end pointer and the
signed word subtraction recovers its full length. -/
theorem scanDistance (pos : 0 < n) (place : Place base n) :
    scriptAt base n ≠ base ∧
      ((scriptAt base n - base).truncate 32).signExtend 64 = word n := by
  have bound := place.bound
  have loc := (place.toNat le_rfl).1
  constructor
  · intro eq
    rw [eq] at loc
    omega
  rw [scriptAt, BitVec.add_comm, BitVec.add_sub_cancel, Tokenizer.extend_small (by omega)]

/-- Every signing script is readable and lies above the signing receiver and its scratch. -/
theorem scanSlice (place : Place base n) : Slice (scriptAt base 0) n :=
  ⟨place.readable (Nat.zero_add n).le, place.apart (by decide), place.apart (by decide)⟩

/-- The exhausted second reader supplies the exact pointer
difference to the original SHA writer. -/
theorem scanWriteAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (object : Held base n m) (pos : 0 < n)
    (iter : readLE m (hashFrame + 168) 8 = scriptAt base n) :
    CheckedArrives permissions ⟨scanExit true, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 548 ∧
      t.regs 10 = context ∧ t.regs 11 = scriptAt base 0 ∧ t.regs 12 = word n ∧
      InputRegs q i j t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have bound := object.1.bound
  obtain ⟨same, extent, small⟩ := countWord bound
  have length := object.2.1
  obtain ⟨ne, width⟩ := scanDistance pos object.1
  have start : scriptAt base 0 = base := BitVec.add_zero _
  simp only [scanExit, ↓reduceIte]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  erw [length]
  rw [same]
  rcases object.1 with ⟨inline, rfl⟩ | ⟨long, -⟩
  · rw [ite_eq_right (by simp [extent]; omega)]
    rv_window mapped ex
    rw [obj, first, codeCount, ite_eq_left inline, growthLow (by omega),
      ite_eq_right (by simpa [scriptAt] using ne)]
    rv_window mapped ex
    rw [top, first]
    refine ⟨access (by decide), ?_⟩
    rw [iter, width]
    exact ⟨_, .refl, rfl, rfl, ctx, start.symm, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩
  have large : ¬n ≤ 28 := by omega
  rw [ite_eq_left (by simp [extent]; omega)]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  erw [object.2.2 long]
  rw [codeCount, ite_eq_right large, countLess bound]
  rv_window mapped ex
  rw [first, ite_eq_right (by simpa [scriptAt, BitVec.add_comm] using ne)]
  rv_window mapped ex
  rw [top, first]
  refine ⟨access (by decide), ?_⟩
  rw [iter, width]
  exact ⟨_, .refl, rfl, rfl, ctx, start.symm, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanWrite
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (object : Held base n m) (pos : 0 < n)
    (iter : readLE m (hashFrame + 168) 8 = scriptAt base n) :
    CheckedArrives permissions ⟨scanExit true, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 548 ∧
      t.regs 10 = context ∧ t.regs 11 = scriptAt base 0 ∧ t.regs 12 = word n ∧
      InputRegs q i i t.regs ∧ t.mem = m) :=
  scanWriteAt mapped ex regs live object pos iter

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
