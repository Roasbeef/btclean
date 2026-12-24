import BtcLean.Impl.ISA.RV64.VerifyScriptCheckerInputs

/-!
  # The checker's copy of the key for any script code

  The method compares the key's length with the size its first byte implies.
  A key of the wrong shape returns zero. Any other key is copied.

  Checked claims:
  * Every key of the wrong shape returns zero with the caller's inputs intact.
  * Every other key is copied into the checker's frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The checker holds a complete copy of the key. -/
structure KeyCopied (script code signature key : List UInt8) (buffer ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- One library call lies on this path. -/
  path : Steps s t
  /-- The next instruction reads the copied tag. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 162
  /-- The method's arguments are in preserved registers. -/
  held : CheckerHeld s.regs t.regs
  /-- The inputs and the saved registers are intact. -/
  memory : CheckerInputs 0 script code signature key buffer ptr address array r s.regs t.mem
  /-- The writes stay in the checker's frame. -/
  confined : Local s.mem t.mem

/-- The method stands at its shape test with its frame saved. -/
theorem AtChecker.inspect {tag : UInt8} {rest : List UInt8} (h : AtChecker flags 0 script code
    signature (tag :: rest) buffer ptr address array r s w) (bound : (tag :: rest).length ≤ 520) :
    CheckedArrives permissions w (fun u =>
      u.pc = coreRV64CheckECDSASignatureBase +
        (if (tag :: rest).length = Spend.keySize tag then 146 else 106) ∧
      CheckerLive w.regs u.regs ∧
      (Spend.HasKeyShape (tag :: rest) → u.regs 16 = address ∧
        u.regs 12 = word (tag :: rest).length ∧ u.regs 8 = w.regs 10 ∧
        u.regs 9 = w.regs 11 ∧ u.regs 19 = w.regs 13 ∧ u.regs 18 = w.regs 14) ∧
      CheckerSaved w.regs u.mem ∧ Framed w.mem u.mem deleteFrame 224 ∧
      ScriptMemory 0 script code signature (tag :: rest) buffer ptr address array r u.mem) := by
  have mapped := h.memory.image.mapped h.memory.size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  obtain ⟨_, _, _, arg, _, _, _, live⟩ := h.args
  obtain ⟨a, start, pc, regs, mem⟩ :=
    checkerStart mapped ex live.1 (arg.symm ▸ h.memory.keyHeader) (by simp) bound
      (h.memory.image.field h.memory.size rfl (by decide)) h.memory.guard
  rw [← h.pc] at start
  have frame : Framed w.mem a.mem deleteFrame 224 :=
    mem.symm ▸ checkerSpills_frame _ w.regs
  have inputs := h.memory.after (checkerInside frame) spareScratch
  have source := inputs.keyInput (by simp) bound
  have read : DataAccess permissions.readable address 1 :=
    ⟨Nat.mod_one _, by simpa using source.read.field 0 1 (by simp)⟩
  obtain ⟨v, steps, loc, hold, good, same⟩ :=
    checkerShape (start.mapped mapped ex.2) ex regs read source.source.opcode (by simp) bound
  rw [← pc] at steps
  exact ⟨v, start.trans steps, loc, hold, good,
    (same.trans mem).symm ▸ checkerSpills_words _ w.regs, same.symm ▸ frame, same.symm ▸ inputs⟩

/-- A well-shaped key is copied before the signature is read. -/
theorem AtChecker.copyKey (h : AtChecker flags 0 script code signature key buffer ptr address
    array r s w) (good : Spend.HasKeyShape key) :
    ∃ out, KeyCopied script code signature key buffer ptr address array r w out := by
  have len := keyCopyLength good
  have bound : key.length ≤ 65 := by omega
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => simp at len
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  have mapped := h.memory.image.mapped h.memory.size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  obtain ⟨a, start, pc, liveAt, args, saved, frame, inputs⟩ := h.inspect (by omega)
  obtain ⟨src, count, obj, sig, scr, ver⟩ := args good
  rw [ite_eq_left (show (tag :: rest).length = Spend.keySize tag from good)] at pc
  obtain ⟨u, path, entry, link, dst, lo, n, hold, same⟩ :=
    checkerCopyCall (start.mapped mapped ex.2) ex liveAt src count obj sig scr ver
  rw [← pc] at path
  obtain ⟨call, stub, atCopy, mem, keptRegs⟩ :=
    (inputs.image.trace path).memcpy inputs.size u.regs
  rw [← entry] at stub
  have ra := (keptRegs 1 (by decide) (by decide)).trans link
  have top := (keptRegs 2 (by decide) (by decide)).trans hold.1.1
  have dest := (keptRegs 10 (by decide) (by decide)).trans dst
  have addr := (keptRegs 11 (by decide) (by decide)).trans lo
  have bytes := (keptRegs 12 (by decide) (by decide)).trans n
  have copy := movePrefix call bytes (by omega)
  rw [dest, addr, mem] at copy
  have input := inputs.keyInput (by simp) (by omega)
  have reply := respond_kept (keyCopyReply atCopy ra top dest bytes len)
  rw [same] at copy
  have writes : Framed a.mem (move call).mem deleteFrame 224 :=
    fun _ _ gap => copy.1 _ _ (gap.storeField 64 _ (by omega))
  refine ⟨move call, (Steps.checked ((start.trans path).trans stub)).trans (.reply reply),
    ra, hold.stub keptRegs, ⟨saved.afterKey copy.1 bound,
      inputs.after (checkerInside writes) spareScratch, ?_, input.source.bound, ?_⟩,
    .frame fun p k dis => (writes _ _ dis).trans (frame p k dis)⟩
  · have startAddr : checkedKey.toNat = 29904 := rfl
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  rw [copy.2 i hi, input.source.contents i hi]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
