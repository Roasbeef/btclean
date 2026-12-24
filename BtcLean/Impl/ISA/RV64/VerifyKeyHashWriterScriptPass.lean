import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptSize

/-!
  # Both RV64 signing scans run to exhaustion

  The initial scan and the post-count scan use the same start,
  end and linked reader. No call may replace the script bytes or
  change the preserved transaction input.

  Checked claims:
  * The first traversal starts at the selected input test.
  * Every count return reaches the second exhausted reader.
  * Both passes preserve the receiver outside the count write.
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


/-- Storing the start pointer establishes the same scan invariant
for either pass and leaves the saved row offset untouched. -/
theorem scanAt_zero (h : InputCursor entry body i i bytes s)
    (slot : readLE s.mem hashFrame 8 = word (104 * i))
    (pc : t.pc = scanPC code.length second)
    (len : t.regs 15 = word (codeCount code.length))
    (regs : InputRegs entry.regs i i t.regs) (held : ScanRegs base t.regs)
    (mem : t.mem = store64 s.mem (hashFrame + 168) base) :
    ScanAt base entry body i bytes code second 0 t := by
  have frame : Framed s.mem t.mem (hashFrame + 72) 536 := by
    rw [mem]
    exact fun _ _ gap => (gap.storeField 96 8 (by decide)).read_store _ _
  refine ⟨pc, len, ?_, h.localStore regs frame, (frame _ _ (away (by decide))).trans slot, held⟩
  rw [mem, readLE_store64]
  exact (BitVec.add_zero _).symm

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Equality of the input indices executes the first complete scan
from the selected branch to the script length calculation. -/
theorem InputCursor.firstScan (h : InputCursor entry body i i bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = coreRV64SignatureHashBase + 588) :
    ∃ t, CheckedTrace permissions s t ∧ ScanDone base entry body i bytes code false t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image source.image).signatureHash source.size
  obtain ⟨u, path, target, regs, mem⟩ := selectRow mapped ex h.regs
  rw [← pc] at path
  have saved := h.offsetStore regs _ mem
  have slot : readLE u.mem hashFrame 8 = word (104 * i) := by rw [mem, readLE_store64]
  have len := (source.ready saved.writes (Nat.zero_le _)).1
  have loaded := ((saved.writes.image source.image).signatureHash source.size).1
  obtain ⟨v, run, site, length, keep, held, after⟩ :=
    scanStart loaded ex saved.regs source.ptr len
  rw [← target] at run
  obtain ⟨t, walk, done⟩ :=
    (scanAt_zero saved slot site length keep held after).walk source source.tokens
  exact ⟨t, path.trans (run.trans walk), done⟩

/-- A completed script count restarts the reader at the original
start and reaches the end again on every return. -/
theorem ScanLive.secondScan (h : ScanLive base entry body i bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = coreRV64SignatureHashBase + 460) :
    ∃ t, CheckedTrace permissions s t ∧ ScanDone base entry body i bytes code true t := by
  obtain ⟨mapped, ex⟩ := (h.live.writes.image source.image).signatureHash source.size
  have len := (source.ready h.live.writes (Nat.zero_le _)).1
  obtain ⟨v, run, site, length, keep, held, after⟩ :=
    scanRestart mapped ex h.live.regs h.regs len
  rw [← pc] at run
  obtain ⟨t, walk, done⟩ :=
    (scanAt_zero h.live h.slot site length keep held after).walk source source.tokens
  exact ⟨t, run.trans walk, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
