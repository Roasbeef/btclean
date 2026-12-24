import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptCall

/-!
  # RV64 continuation after each signing token

  The two tests reload the opcode only on reader success. The
  size field then selects the inline or the external loop. Failure
  at the end of a well-formed script exits the appropriate pass.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * Each nonseparator returns to the next reader call.
  * The final failed read reaches the length or payload block.
  * Both branches leave all signing memory unchanged.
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


/-- The two failed reads reach different parts of the caller. -/
def scanExit (second : Bool) : Word :=
  if second then coreRV64SignatureHashBase + 516 else coreRV64SignatureHashBase + 432

/-- A successful read of a nonseparator token leaves the count and
script start unchanged and prepares the next call. -/
theorem scanAgainAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (object : Held base n m)
    (yes : r 10 = 1)
    (op : ((readLE m (hashFrame + 156) 4).truncate 32).signExtend 64 ≠ 171) (second : Bool) :
    CheckedArrives permissions ⟨scanLink n second, r, m⟩ (fun t =>
      t.pc = scanPC n second ∧ t.regs 15 = word (codeCount n) ∧ InputRegs q i j t.regs ∧
      ScanRegs base t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op_held, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  obtain ⟨same, extent, small⟩ := countWord object.1.bound
  have length := object.2.1
  cases second <;> by_cases inline : n ≤ 28 <;>
    simp only [scanLink, inline, Bool.false_eq_true, ↓reduceIte] <;> rv_window mapped ex
  all_goals
    rw [yes]
    first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
    rv_window mapped ex
    rw [top]
    refine ⟨access (by decide), ?_⟩
    rw [op_held, ite_eq_right (by simpa using op)]
    rv_window mapped ex
    rw [obj]
    refine ⟨access (by decide), ?_⟩
    erw [length]
    rw [cap, same]
    first
      | rw [ite_eq_left (by simp [extent]; omega)]
      | rw [ite_eq_right (by simp [extent]; omega)]
    exact ⟨_, .refl, by simp only [scanPC, inline, Bool.false_eq_true, ↓reduceIte]; rfl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op_held, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanAgain
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (object : Held base n m)
    (yes : r 10 = 1)
    (op : ((readLE m (hashFrame + 156) 4).truncate 32).signExtend 64 ≠ 171) (second : Bool) :
    CheckedArrives permissions ⟨scanLink n second, r, m⟩ (fun t =>
      t.pc = scanPC n second ∧ t.regs 15 = word (codeCount n) ∧ InputRegs q i i t.regs ∧
      ScanRegs base t.regs ∧ t.mem = m) :=
  scanAgainAt mapped ex regs live object yes op second

/-- An empty suffix returns false. Neither exit reads the stale
opcode or tries to load another script byte. -/
theorem scanStopAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (no : r 10 = 0) (second : Bool) :
    CheckedArrives permissions ⟨scanLink n second, r, m⟩ (fun t =>
      t.pc = scanExit second ∧ InputRegs q i j t.regs ∧
      ScanRegs base t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  cases second <;> by_cases inline : n ≤ 28 <;>
    simp only [scanLink, inline, Bool.false_eq_true, ↓reduceIte] <;> rv_window mapped ex
  all_goals
    rw [no]
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanStop
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (no : r 10 = 0) (second : Bool) :
    CheckedArrives permissions ⟨scanLink n second, r, m⟩ (fun t =>
      t.pc = scanExit second ∧ InputRegs q i i t.regs ∧
      ScanRegs base t.regs ∧ t.mem = m) :=
  scanStopAt mapped ex regs live no second

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
