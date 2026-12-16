import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptStart

/-!
  # The RV64 script length and second scan

  No CODESEPARATOR has been seen by the first pass. Core subtracts
  zero from the inline length and calls the same CompactSize writer
  as for the input count. Its return resets the iterator for pass two.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The count is the exact processed script length.
  * The real helper link returns to +460.
  * The second scan again starts at offset zero.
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


/-- The first exhausted reader passes the full length minus its
zero separator count to the linked CompactSize writer. -/
theorem scanLengthAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨scanExit false, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 460 ∧
      t.regs 10 = context ∧ t.regs 11 = word n ∧
      InputRegs q i j t.regs ∧ ScanRegs t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have extent : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have small := Tokenizer.extend_small (n := n) (by omega)
  simp only [scanExit, Bool.false_eq_true, ↓reduceIte]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  erw [length]
  rw [small, ite_eq_left (by simp [extent]; omega)]
  rv_window mapped ex
  rw [count, show word n - 0 = word n by simp, small, growthLow (by omega)]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
    ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanLength
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨scanExit false, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 460 ∧
      t.regs 10 = context ∧ t.regs 11 = word n ∧
      InputRegs q i i t.regs ∧ ScanRegs t.regs ∧ t.mem = m) :=
  scanLengthAt mapped ex regs live length bound

/-- Returning from the count writer stores the original script
start back into the iterator and rejoins the second inline pass. -/
theorem scanRestartAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 460, r, m⟩ (fun t =>
      t.pc = scanPC true ∧ t.regs 15 = word n ∧ InputRegs q i j t.regs ∧
      ScanRegs t.regs ∧ t.mem = store64 m (hashFrame + 168) (checkFrame + 56)) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have extent : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rv_window mapped ex
  rv_stores mapped ex as stored with [top, first]
  rv_window stored ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  rw [DisjointRead.read_store (away (by decide))]
  erw [length]
  rw [Tokenizer.extend_small (by omega), ite_eq_left (by simp [extent]; omega)]
  exact ⟨_, .refl, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
    ⟨obj, rfl, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanRestart
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 460, r, m⟩ (fun t =>
      t.pc = scanPC true ∧ t.regs 15 = word n ∧ InputRegs q i i t.regs ∧
      ScanRegs t.regs ∧ t.mem = store64 m (hashFrame + 168) (checkFrame + 56)) :=
  scanRestartAt mapped ex regs live length bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
