import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptBack

/-!
  # RV64 signing script cursor at either reader site

  The local iterator points to the next token in the original
  script. No caller can select a new suffix on return.

  Checked claims:
  * Both scans call the checked reader on the reached suffix.
  * An entire token advances the same cursor and receiver.
  * The end read exits with the local iterator at the script end.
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


/-- The reader starts from the current cursor with the
original length available for end-pointer construction. -/
def ScanAt (base : Word) (entry : State) (body : TxBody) (i : Nat) (bytes code : List UInt8)
    (second : Bool) (pos : Nat) (s : State) : Prop :=
  s.pc = scanPC code.length second ∧ s.regs 15 = word (codeCount code.length) ∧
    readLE s.mem (hashFrame + 168) 8 = scriptAt base pos ∧ ScanLive base entry body i bytes s

/-- A complete pass reaches the appropriate exit with its iterator
at the end of the object. -/
def ScanDone (base : Word) (entry : State) (body : TxBody) (i : Nat) (bytes code : List UInt8)
    (second : Bool) (s : State) : Prop :=
  s.pc = scanExit second ∧ readLE s.mem (hashFrame + 168) 8 = scriptAt base code.length ∧
    ScanLive base entry body i bytes s

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked call returns the actual result on the remaining
suffix and preserves the input loop and SHA state. -/
theorem ScanAt.read (h : ScanAt base entry body i bytes code second pos s)
    (source : ScriptSource script code base entry) (fit : pos ≤ code.length) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = scanLink code.length second ∧
      ScanLive base entry body i bytes t ∧
      Core.ReadResult (code.drop pos) (scriptAt base pos) (readLE t.mem (hashFrame + 168) 8)
        (readLE t.mem (hashFrame + 156) 4) (t.regs 10) := by
  obtain ⟨pc, len, cursor, live⟩ := h
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  obtain ⟨call, path, target, args, regs, held, mem⟩ :=
    scanCall mapped ex live.live.regs live.regs len (source.ready live.live.writes fit).1 second
  rw [← pc] at path
  have atCall := live.move regs held mem
  obtain ⟨t, run, ret, save, keep, res⟩ := scanRead source atCall.live.writes args fit
    (by rw [mem]; exact cursor)
  rw [← target] at run
  exact ⟨t, path.trans run, ret, atCall.read save keep, res⟩

/-- A whole nonseparator token returns to the same reader
site, advancing past every payload byte. -/
theorem ScanAt.step {tok : Script.Token} {tail : List UInt8}
    (h : ScanAt base entry body i bytes code second pos s)
    (source : ScriptSource script code base entry) (lt : pos < code.length)
    (read : Script.Token.read code[pos] (code.drop (pos + 1)) = some (tok, tail))
    (other : tok.opcode ≠ 171) :
    ∃ t, CheckedTrace permissions s t ∧
      ScanAt base entry body i bytes code second (code.length - tail.length) t := by
  obtain ⟨back, path, pc, live, res⟩ := h.read source lt.le
  obtain ⟨yes, iter, op⟩ := scanNext lt read other res
  have len := (source.ready live.live.writes lt.le).1
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  obtain ⟨t, run, site, value, regs, held, mem⟩ :=
    scanAgain mapped ex live.live.regs live.regs len yes op second
  rw [← pc] at run
  exact ⟨t, path.trans run, site, value, by rw [mem]; exact iter, live.move regs held mem⟩

/-- At the end of the script an actual failed call leaves the
iterator at the end and exits the scan. -/
theorem ScanAt.finish (h : ScanAt base entry body i bytes code second code.length s)
    (source : ScriptSource script code base entry) :
    ∃ t, CheckedTrace permissions s t ∧ ScanDone base entry body i bytes code second t := by
  obtain ⟨back, path, pc, live, res⟩ := h.read source le_rfl
  rw [Core.ReadResult, List.drop_length, Scan.read] at res
  have iter : readLE back.mem (hashFrame + 168) 8 = scriptAt base code.length :=
    res.2.2.trans (BitVec.add_zero _)
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  obtain ⟨t, run, site, regs, held, mem⟩ :=
    scanStop mapped ex live.live.regs live.regs res.1 second
  rw [← pc] at run
  exact ⟨t, path.trans run, site, by rw [mem]; exact iter, live.move regs held mem⟩

/-- Every separator-free suffix runs to exhaustion by an actual
sequence of checked reader calls. -/
theorem ScanAt.walk (h : ScanAt base entry body i bytes code second pos s)
    (source : ScriptSource script code base entry) (tokens : Spend.SeparatorFree code pos) :
    ∃ t, CheckedTrace permissions s t ∧ ScanDone base entry body i bytes code second t := by
  obtain ⟨trace⟩ := tokens
  induction trace generalizing s with
  | done => exact h.finish source
  | next lt read other _ ih =>
    obtain ⟨mid, path, next⟩ := h.step source lt read other
    obtain ⟨t, run, done⟩ := ih next
    exact ⟨t, path.trans run, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
