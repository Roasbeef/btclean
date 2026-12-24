import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptLive

/-!
  # Two RV64 scan calls with the same suffix bound

  The same reader runs before and after the script length write.
  All sites form the end pointer from the size field in x15
  and pass the same local iterator and opcode references.

  Checked claims:
  * Each scan block preserves the effective and original indices separately.
  * The inline and external calls set the correct links and a null data pointer.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- The four caller blocks. A long script takes its start from the pointer. -/
def scanPC (n : Nat) (second : Bool) : Word :=
  if n ≤ 28 then
    if second then coreRV64SignatureHashBase + 466 else coreRV64SignatureHashBase + 382
  else if second then coreRV64SignatureHashBase + 498 else coreRV64SignatureHashBase + 414

/-- The low word of a size field covers every script within the limit. -/
theorem countWord (bound : n ≤ 10000) :
    ((word (codeCount n)).truncate 32).signExtend 64 = word (codeCount n) ∧
      (word (codeCount n)).toNat = codeCount n ∧ (codeCount n ≤ 28 ↔ n ≤ 28) := by
  have small : codeCount n ≤ 10029 := by unfold codeCount; split <;> omega
  refine ⟨Tokenizer.extend_small (by omega), Nat.mod_eq_of_lt (by omega), ?_⟩
  unfold codeCount
  split <;> omega

/-- Subtracting the bias from the size field of an external script gives its length. -/
theorem countLess (bound : n ≤ 10000) :
    ((word (n + 29) + -29).truncate 32).signExtend 64 = word n := by
  rw [show word (n + 29) + -29 = word n by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]; exact BitVec.add_zero _]
  exact Tokenizer.extend_small (by omega)

/-- All caller blocks pass the end of the actual script and
the two stack references to the loaded GetScriptOp helper. -/
theorem scanCallAt
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (live : ScanRegs base r)
    (length : r 15 = word (codeCount n)) (object : Held base n m) (second : Bool) :
    CheckedArrives permissions ⟨scanPC n second, r, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ScanCall base second n t.regs ∧
      InputRegs q i j t.regs ∧ ScanRegs base t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  obtain ⟨obj, cap, first, count⟩ := live
  obtain ⟨place, -, ptr⟩ := object
  rcases place with ⟨inline, rfl⟩ | ⟨long, bound, -, -⟩
  · rw [codeCount, ite_eq_left inline] at length
    cases second <;> simp only [scanPC, inline, Bool.false_eq_true, ↓reduceIte] <;>
      rv_window mapped ex
    all_goals
      rw [length, growthLow (by omega), obj]
      exact ⟨_, .refl, rfl, ⟨by rw [scanLink, ite_eq_left inline]; rfl, top, pointer, rfl,
          localPtr, rfl⟩,
        ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
        ⟨obj, cap, first, count⟩, rfl⟩
  have large : ¬n ≤ 28 := by omega
  rw [codeCount, ite_eq_right large] at length
  cases second <;> simp only [scanPC, large, Bool.false_eq_true, ↓reduceIte] <;>
    rv_window mapped ex
  all_goals
    rw [obj]
    refine ⟨access (by decide), ?_⟩
    erw [ptr long]
    rw [length, countLess bound]
    exact ⟨_, .refl, rfl, ⟨by rw [scanLink, ite_eq_right large]; rfl, top, pointer, rfl,
        localPtr, rfl⟩,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩,
      ⟨obj, cap, first, count⟩, rfl⟩

/-- The same block specializes to equal original and effective indices. -/
theorem scanCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i i r) (live : ScanRegs base r)
    (length : r 15 = word (codeCount n)) (object : Held base n m) (second : Bool) :
    CheckedArrives permissions ⟨scanPC n second, r, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ScanCall base second n t.regs ∧
      InputRegs q i i t.regs ∧ ScanRegs base t.regs ∧ t.mem = m) :=
  scanCallAt mapped ex regs live length object second

/-- A complete nonseparator read advances the iterator by its full
encoded width and writes a nonseparator opcode to the caller. -/
theorem scanNext {tok : Script.Token} {tail : List UInt8} {p op value : Word}
    (lt : pos < code.length)
    (read : Script.Token.read code[pos] (code.drop (pos + 1)) = some (tok, tail))
    (other : tok.opcode ≠ 171)
    (res : Core.ReadResult (code.drop pos) (scriptAt base pos) p op value) :
    value = 1 ∧ p = scriptAt base (code.length - tail.length) ∧
      (op.truncate 32).signExtend 64 ≠ 171 := by
  rw [Core.ReadResult, List.drop_eq_getElem_cons lt, Scan.read, read] at res
  rw [(Spend.tokenCursor lt read).1, scriptAt_add]
  refine ⟨res.1, res.2.2, ?_⟩
  have bound := tok.opcode.toNat_lt
  rw [res.2.1, Tokenizer.extend_small (by omega)]
  exact fun h => other (byteWord_eq.mp h)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
