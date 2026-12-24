import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptStart

/-!
  # The RV64 script length and second scan

  No CODESEPARATOR has been seen by the first pass. Core subtracts
  zero from the script length and calls the same CompactSize writer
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- The first exhausted reader passes the full length minus its
zero separator count to the linked CompactSize writer. -/
theorem scanLengthAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (object : Held base n m) :
    CheckedArrives permissions ⟨scanExit false, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 460 ∧
      t.regs 10 = context ∧ t.regs 11 = word n ∧
      InputRegs q i j t.regs ∧ ScanRegs base t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have bound := object.1.bound
  obtain ⟨same, extent, small⟩ := countWord bound
  have length := object.2.1
  have low : word n <<< 32 >>> 32 = word n := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  simp only [scanExit, Bool.false_eq_true, ↓reduceIte]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  erw [length]
  rw [same]
  by_cases inline : n ≤ 28
  · rw [ite_eq_left (by simp [extent]; omega)]
    rv_window mapped ex
    rw [count, codeCount, ite_eq_left inline, show word n - 0 = word n by simp,
      Tokenizer.extend_small (by omega), low]
    exact ⟨_, .refl, rfl, rfl, ctx, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩
  rw [ite_eq_right (by simp [extent]; omega)]
  rv_window mapped ex
  rw [count, codeCount, ite_eq_right inline, countLess bound, show word n - 0 = word n by simp,
    Tokenizer.extend_small (by omega), low]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
    ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanLength
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (object : Held base n m) :
    CheckedArrives permissions ⟨scanExit false, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 460 ∧
      t.regs 10 = context ∧ t.regs 11 = word n ∧
      InputRegs q i i t.regs ∧ ScanRegs base t.regs ∧ t.mem = m) :=
  scanLengthAt mapped ex regs live object

/-- Returning from the count writer stores the original script
start back into the iterator and rejoins the second inline pass. -/
theorem scanRestartAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (object : Held base n m) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 460, r, m⟩ (fun t =>
      t.pc = scanPC n true ∧ t.regs 15 = word (codeCount n) ∧ InputRegs q i j t.regs ∧
      ScanRegs base t.regs ∧ t.mem = store64 m (hashFrame + 168) base) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  obtain ⟨same, extent, small⟩ := countWord object.1.bound
  have length := object.2.1
  rv_window mapped ex
  rv_stores mapped ex as stored with [top, first]
  rv_window stored ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  rw [DisjointRead.read_store (away (by decide))]
  erw [length]
  rw [same]
  by_cases inline : n ≤ 28
  · rw [ite_eq_left (by simp [extent]; omega)]
    exact ⟨_, .refl, by rw [scanPC, ite_eq_left inline]; rfl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, rfl, first, count⟩, rfl⟩
  rw [ite_eq_right (by simp [extent]; omega)]
  exact ⟨_, .refl, by rw [scanPC, ite_eq_right inline]; rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
    ⟨obj, rfl, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanRestart
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (object : Held base n m) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 460, r, m⟩ (fun t =>
      t.pc = scanPC n true ∧ t.regs 15 = word (codeCount n) ∧ InputRegs q i i t.regs ∧
      ScanRegs base t.regs ∧ t.mem = store64 m (hashFrame + 168) base) :=
  scanRestartAt mapped ex regs live object

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
