import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerReady
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerShape

/-!
  # Inspecting the two original public key pointers

  The checked call supplies the vector, guard, link and caller registers.
  The only writes before the copy are the checker's own stack saves.

  Checked claims:
  * Every nonempty input reaches the branch selected by its actual bytes.
  * Every key of the wrong shape returns zero to EvalChecksig.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The method reads the tag from the original key and selects the length branch. -/
theorem CheckerReady.inspect {bits : Word} {tag : UInt8} {rest : List UInt8}
    (h : CheckerReady hash signature (tag :: rest) ptr address array r w bits)
    (size : hash.length = 20) (bound : (tag :: rest).length ≤ 520) :
    CheckedArrives permissions w (fun u =>
      u.pc = coreRV64CheckECDSASignatureBase +
        (if (tag :: rest).length = Spend.keySize tag then 146 else 106) ∧
      CheckerLive w.regs u.regs ∧
      (Spend.HasKeyShape (tag :: rest) → u.regs 16 = address ∧
        u.regs 12 = word (tag :: rest).length ∧ u.regs 8 = w.regs 10 ∧
        u.regs 9 = w.regs 11 ∧ u.regs 19 = w.regs 13 ∧ u.regs 18 = w.regs 14) ∧
      CheckerSaved w.regs u.mem ∧ Framed w.mem u.mem deleteFrame 224 ∧
      CodeMemory hash signature (tag :: rest) ptr address array r u.mem) := by
  obtain ⟨_, _, _, arg, _, _, _, live⟩ := h.args
  have header := h.memory.keyHeader
  obtain ⟨a, start, pc, regs, mem⟩ :=
    checkerStart h.mapped h.access live.1 (arg.symm ▸ header) (by simp) bound
      (h.memory.image.field size rfl (by decide)) h.memory.guard
  rw [← h.pc] at start
  have frame : Framed w.mem a.mem deleteFrame 224 :=
    mem.symm ▸ checkerSpills_frame _ w.regs
  have inputs := h.memory.after (checkerInside frame) size
  obtain ⟨read, first⟩ := inputs.keyTag bound
  obtain ⟨v, steps, loc, hold, good, same⟩ :=
    checkerShape (start.mapped h.mapped h.access.2) h.access regs read first (by simp) bound
  rw [← pc] at steps
  exact ⟨v, start.trans steps, loc, hold, good,
    (same.trans mem).symm ▸ checkerSpills_words _ w.regs, same.symm ▸ frame, same.symm ▸ inputs⟩

/-- At completion of the key test the selected branch is determined
by the original tag and length, with the entire saved frame intact. -/
theorem AtChecker.inspect {tag : UInt8} {rest : List UInt8}
    (h : AtChecker hash signature (tag :: rest) ptr address array s t w)
    (size : hash.length = 20) (bound : (tag :: rest).length ≤ 520) :
    CheckedArrives permissions w (fun u =>
      u.pc = coreRV64CheckECDSASignatureBase +
        (if (tag :: rest).length = Spend.keySize tag then 146 else 106) ∧
      CheckerLive w.regs u.regs ∧
      (Spend.HasKeyShape (tag :: rest) → u.regs 16 = address ∧
        u.regs 12 = word (tag :: rest).length ∧ u.regs 8 = w.regs 10 ∧
        u.regs 9 = w.regs 11 ∧ u.regs 19 = w.regs 13 ∧ u.regs 18 = w.regs 14) ∧
      CheckerSaved w.regs u.mem ∧ Framed w.mem u.mem deleteFrame 224 ∧
      CodeMemory hash signature (tag :: rest) ptr address array t.regs u.mem) := by
  exact h.ready.inspect size bound

/-- Every malformed nonempty key returns zero to the real EvalChecksig
caller, with its stack, arguments, script and registers preserved. -/
theorem AtChecker.reject
    (h : AtChecker hash signature key ptr address array s t w)
    (size : hash.length = 20) (pos : 0 < key.length) (bound : key.length ≤ 520)
    (bad : ¬ Spend.HasKeyShape key) :
    Returns permissions w (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored w.regs u.regs ∧ CheckLive array u.regs ∧ u.regs 24 = 1 ∧
      Framed w.mem u.mem deleteFrame 224 ∧
      CodeMemory hash signature key ptr address array t.regs u.mem) := by
  cases key with
  | nil => simp at pos
  | cons tag rest =>
    obtain ⟨a, path, pc, regs, _, saved, frame, inputs⟩ := h.inspect size bound
    rw [Spend.HasKeyShape] at bad
    rw [ite_eq_right bad] at pc
    obtain ⟨link, _, _, _, _, _, one, live⟩ := h.args
    obtain ⟨pre, u, trace, decoded, step, loc, keep, result, mem⟩ :=
      returnBadKey (path.mapped h.mapped h.access.2) h.access regs saved live.1
        (by rw [link]; decide) inputs.guard
    rw [← pc] at trace
    have s8 : u.regs 24 = w.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨pre, u, path.trans trace, decoded, step, loc.trans link, result, keep,
      live.restored keep, s8.trans one, mem.symm ▸ frame, mem.symm ▸ inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
