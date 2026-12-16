import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptAt

/-!
  # RV64 entry into the selected signing script

  Equality of the two live indices sends control to the offset
  save and back to the inline object test. Only the short path
  applies to a P2PKH script after signature deletion.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The selected branch saves the original 104-byte stride.
  * The first pass begins at the start of the inline object.
  * The first call receives the original length.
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


/-- When both indices identify the selected row, Core saves its
offset and jumps to the inline object length load. -/
theorem selectRow
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 588, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 358 ∧ InputRegs q i i t.regs ∧
      t.mem = store64 m hashFrame (word (104 * i))) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [selected, index, ite_eq_left (by simp)]
  rv_window mapped ex
  rv_stores mapped ex as stored with [top, offset]
  exact ⟨_, .refl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- Both possible signing lengths enter the inline scan with a
zero separator count, x25 at the script start and x15 at the size. -/
theorem scanStartAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (obj : q 11 = checkFrame + 56)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 358, r, m⟩ (fun t =>
      t.pc = scanPC false ∧ t.regs 15 = word n ∧ InputRegs q i j t.regs ∧
      ScanRegs t.regs ∧ t.mem = store64 m (hashFrame + 168) (checkFrame + 56)) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  have addr := script.trans obj
  have extent : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rv_window mapped ex
  rw [addr]
  refine ⟨access (by decide), ?_⟩
  erw [length]
  rw [Tokenizer.extend_small (by omega), ite_eq_left (by simp [extent]; omega)]
  rv_window mapped ex
  rv_stores mapped ex as stored with [top]
  rw [ite_eq_right (by simp [extent]; omega)]
  exact ⟨_, .refl, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
    ⟨addr, rfl, rfl, rfl⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanStart
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (obj : q 11 = checkFrame + 56)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 358, r, m⟩ (fun t =>
      t.pc = scanPC false ∧ t.regs 15 = word n ∧ InputRegs q i i t.regs ∧
      ScanRegs t.regs ∧ t.mem = store64 m (hashFrame + 168) (checkFrame + 56)) :=
  scanStartAt mapped ex regs obj length bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
