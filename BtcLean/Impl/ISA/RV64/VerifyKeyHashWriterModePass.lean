import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeScan
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptSize

/-!
  # Common RV64 script entry for both outpoint paths

  The isolated branch has already saved the selected offset.
  The other branch performs its comparison and save at +588.

  Checked claims:
  * Both paths use the same +358 reader and current row offset.
  * A fresh read through the entire script starts at the saved pointer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos : Nat} {second : Bool}

/-- Storing the start pointer establishes the same scan invariant
for either pass and leaves the saved row offset untouched. -/
theorem readerAt_zero (h : Cursor entry body i j method bytes s)
    (slot : readLE s.mem hashFrame 8 = word (104 * i))
    (pc : t.pc = scanPC code.length second)
    (len : t.regs 15 = word (codeCount code.length))
    (regs : InputRegs entry.regs i j t.regs) (held : ScanRegs base t.regs)
    (mem : t.mem = store64 s.mem (hashFrame + 168) base) :
    ReaderAt base entry body i j method bytes code second 0 t := by
  have frame : Framed s.mem t.mem (hashFrame + 72) 536 := by
    rw [mem]
    exact fun _ _ gap => (gap.storeField 96 8 (by decide)).read_store _ _
  refine ⟨pc, len, ?_, h.localStore regs frame, (frame _ _ (away (by decide))).trans slot, held⟩
  rw [mem, readLE_store64]
  exact (BitVec.add_zero _).symm

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The signed record reaches +358 with the correct selected offset,
either directly or by the checked equality branch from +588. -/
theorem Cursor.selected (h : Cursor entry body i j method bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = pointReturn method)
    (off : anyoneCanPay method.toUInt32 → readLE s.mem hashFrame 8 = word (104 * i))
    (chosen : j = selectedInput i method.toUInt32) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64SignatureHashBase + 358 ∧
      Cursor entry body i j method bytes t ∧ readLE t.mem hashFrame 8 = word (104 * i) := by
  unfold pointReturn at pc
  by_cases one : anyoneCanPay method.toUInt32
  · rw [ite_eq_left one] at pc
    exact ⟨s, .refl, pc, h, off one⟩
  rw [ite_eq_right one] at pc
  rw [selectedInput, ite_eq_right one] at chosen
  subst j
  obtain ⟨mapped, ex⟩ := (h.writes.image source.image).signatureHash source.size
  obtain ⟨u, path, target, regs, mem⟩ := selectRow mapped ex h.regs
  rw [← pc] at path
  exact ⟨u, path, target, h.offsetStore regs _ mem, by rw [mem, readLE_store64]⟩

/-- The first measured reader consumes every nonseparator token. -/
theorem Cursor.firstScan (h : Cursor entry body i j method bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = pointReturn method)
    (off : anyoneCanPay method.toUInt32 → readLE s.mem hashFrame 8 = word (104 * i))
    (chosen : j = selectedInput i method.toUInt32) :
    ∃ t, CheckedTrace permissions s t ∧
      ReaderDone base entry body i j method bytes code false t := by
  obtain ⟨u, path, target, saved, slot⟩ := h.selected source pc off chosen
  have len := (source.ready saved.writes (Nat.zero_le _)).1
  obtain ⟨loaded, ex⟩ := (saved.writes.image source.image).signatureHash source.size
  obtain ⟨v, run, site, length, keep, held, after⟩ :=
    scanStartAt loaded ex saved.regs source.ptr len
  rw [← target] at run
  obtain ⟨t, walk, done⟩ :=
    (readerAt_zero saved slot site length keep held after).walk source source.tokens
  exact ⟨t, path.trans (run.trans walk), done⟩

/-- A completed script count restarts the reader at the original
start and reaches the end again on every return. -/
theorem Reader.secondScan (h : Reader base entry body i j method bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = coreRV64SignatureHashBase + 460) :
    ∃ t, CheckedTrace permissions s t ∧
      ReaderDone base entry body i j method bytes code true t := by
  obtain ⟨mapped, ex⟩ := (h.live.writes.image source.image).signatureHash source.size
  have len := (source.ready h.live.writes (Nat.zero_le _)).1
  obtain ⟨v, run, site, length, keep, held, after⟩ :=
    scanRestartAt mapped ex h.live.regs h.regs len
  rw [← pc] at run
  obtain ⟨t, walk, done⟩ :=
    (readerAt_zero h.live h.slot site length keep held after).walk source source.tokens
  exact ⟨t, run.trans walk, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
