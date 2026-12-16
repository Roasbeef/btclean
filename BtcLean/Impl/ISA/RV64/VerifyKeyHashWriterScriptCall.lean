import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptLive

/-!
  # Two RV64 scan calls with the same suffix bound

  The same reader runs before and after the script length write.
  Both sites form the inline end pointer from the length in x15
  and pass the same local iterator and opcode references.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The two calls set the correct links and a null data pointer.
  * Successful reads advance by the entire token width.
  * The loaded opcode word cannot equal the separator for these tokens.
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


/-- The two short-script caller blocks differ only in their addresses. -/
def scanPC (second : Bool) : Word :=
  if second then coreRV64SignatureHashBase + 466 else coreRV64SignatureHashBase + 382

/-- Both inline caller blocks pass the end of the actual script and
the two stack references to the loaded GetScriptOp helper. -/
theorem scanCallAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs r)
    (length : r 15 = word n) (bound : n ≤ 25) (second : Bool) :
    CheckedArrives permissions ⟨scanPC second, r, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ScanCall second n t.regs ∧
      InputRegs q i j t.regs ∧ ScanRegs t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  cases second <;> simp only [scanPC, Bool.false_eq_true, ↓reduceIte] <;>
    rv_window mapped ex
  all_goals
    rw [length, growthLow (by omega), obj]
    exact ⟨_, .refl, rfl, ⟨rfl, top, pointer, rfl, localPtr, rfl⟩,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs r)
    (length : r 15 = word n) (bound : n ≤ 25) (second : Bool) :
    CheckedArrives permissions ⟨scanPC second, r, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ScanCall second n t.regs ∧
      InputRegs q i i t.regs ∧ ScanRegs t.regs ∧ t.mem = m) :=
  scanCallAt mapped ex regs live length bound second

/-- A complete nonseparator read advances the iterator by its full
encoded width and writes a nonseparator opcode to the caller. -/
theorem scanNext {tok : Script.Token} {tail : List UInt8} {p op value : Word}
    (lt : pos < code.length)
    (read : Script.Token.read code[pos] (code.drop (pos + 1)) = some (tok, tail))
    (other : tok.opcode ≠ 171)
    (res : Core.ReadResult (code.drop pos) (lockAt pos) p op value) :
    value = 1 ∧ p = lockAt (code.length - tail.length) ∧
      (op.truncate 32).signExtend 64 ≠ 171 := by
  rw [Core.ReadResult, List.drop_eq_getElem_cons lt, Scan.read, read] at res
  rw [(Spend.tokenCursor lt read).1, lockAt_add]
  refine ⟨res.1, res.2.2, ?_⟩
  have bound := tok.opcode.toNat_lt
  rw [res.2.1, Tokenizer.extend_small (by omega)]
  exact fun h => other (byteWord_eq.mp h)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
