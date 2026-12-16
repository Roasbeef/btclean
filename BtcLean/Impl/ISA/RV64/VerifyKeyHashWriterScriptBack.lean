import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptCall

/-!
  # RV64 continuation after each signing token

  The two tests reload the opcode only on reader success. The
  original script length then selects the inline loop. Failure
  at the end of a well-formed script exits the appropriate pass.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * Each nonseparator returns to the next inline reader call.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- The two failed reads reach different parts of the caller. -/
def scanExit (second : Bool) : Word :=
  if second then coreRV64SignatureHashBase + 516 else coreRV64SignatureHashBase + 432

/-- A successful read of a nonseparator token leaves the count and
script start unchanged and prepares the next call. -/
theorem scanAgainAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25)
    (yes : r 10 = 1)
    (op : ((readLE m (hashFrame + 156) 4).truncate 32).signExtend 64 ≠ 171) (second : Bool) :
    CheckedArrives permissions ⟨scanLink second, r, m⟩ (fun t =>
      t.pc = scanPC second ∧ t.regs 15 = word n ∧ InputRegs q i j t.regs ∧
      ScanRegs t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op_held, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  have extent : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  cases second <;> simp only [scanLink, Bool.false_eq_true, ↓reduceIte] <;>
    rv_window mapped ex
  all_goals
    rw [yes, ite_eq_right (by decide)]
    rv_window mapped ex
    rw [top]
    refine ⟨access (by decide), ?_⟩
    rw [op_held, ite_eq_right (by simpa using op)]
    rv_window mapped ex
    rw [obj]
    refine ⟨access (by decide), ?_⟩
    erw [length]
    rw [cap, Tokenizer.extend_small (by omega), ite_eq_left (by simp [extent]; omega)]
    exact ⟨_, .refl, rfl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op_held, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanAgain
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25)
    (yes : r 10 = 1)
    (op : ((readLE m (hashFrame + 156) 4).truncate 32).signExtend 64 ≠ 171) (second : Bool) :
    CheckedArrives permissions ⟨scanLink second, r, m⟩ (fun t =>
      t.pc = scanPC second ∧ t.regs 15 = word n ∧ InputRegs q i i t.regs ∧
      ScanRegs t.regs ∧ t.mem = m) :=
  scanAgainAt mapped ex regs live length bound yes op second

/-- An empty suffix returns false. Neither exit reads the stale
opcode or tries to load another script byte. -/
theorem scanStopAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (no : r 10 = 0) (second : Bool) :
    CheckedArrives permissions ⟨scanLink second, r, m⟩ (fun t =>
      t.pc = scanExit second ∧ InputRegs q i j t.regs ∧
      ScanRegs t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  cases second <;> simp only [scanLink, Bool.false_eq_true, ↓reduceIte] <;>
    rv_window mapped ex
  all_goals
    rw [no, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanStop
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (no : r 10 = 0) (second : Bool) :
    CheckedArrives permissions ⟨scanLink second, r, m⟩ (fun t =>
      t.pc = scanExit second ∧ InputRegs q i i t.regs ∧
      ScanRegs t.regs ∧ t.mem = m) :=
  scanStopAt mapped ex regs live no second

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
