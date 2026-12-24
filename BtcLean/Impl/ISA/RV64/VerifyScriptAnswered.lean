import BtcLean.Impl.ISA.RV64.VerifyScriptKeyCopied

/-!
  # A key of the wrong shape for any script code

  The method returns zero before it copies the key or hashes anything.

  Checked claims:
  * The caller finds zero with its registers and all its inputs intact.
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

/-- The method has returned its decision to the helper. -/
structure Answered (flags : Flags) (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r : Nat → Word) (result : Bool) (s t : State) : Prop where
  /-- The path may contain library calls. -/
  path : Steps s t
  /-- Control is at the store of the decision. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 530
  /-- The result register holds the decision. -/
  value : t.regs 10 = if result then 1 else 0
  /-- The helper's arguments are intact. -/
  args : Args flags 0 array t.regs
  /-- The helper keeps its success value in x24. -/
  one : t.regs 24 = 1
  /-- Both fixed registers are intact. -/
  globals : GlobalRegs s.regs t.regs
  /-- The helper's inputs are intact. -/
  memory : ScriptMemory 0 script code signature key buffer ptr address array r t.mem
  /-- The method wrote only its frames and the signature's allocation. -/
  confined : Local s.mem t.mem

/-- Every nonempty key of the wrong shape is rejected. -/
theorem AtChecker.reject (h : AtChecker flags 0 script code signature key buffer ptr address
    array r s w) (pos : 0 < key.length) (bound : key.length ≤ 520)
    (bad : ¬ Spend.HasKeyShape key) :
    ∃ u, Answered flags script code signature key buffer ptr address array r false w u := by
  cases key with
  | nil => simp at pos
  | cons tag rest =>
    have mapped := h.memory.image.mapped h.memory.size
      (imageIndex coreRV64CheckECDSASignatureBase) (code := coreRV64CheckECDSASignature)
      rfl (by decide +kernel)
    have ex := executable .checkECDSA (by decide +kernel)
    obtain ⟨a, path, pc, regs, _, saved, frame, inputs⟩ := h.inspect bound
    rw [Spend.HasKeyShape] at bad
    rw [ite_eq_right bad] at pc
    obtain ⟨link, _, _, _, _, _, one, live⟩ := h.args
    obtain ⟨pre, u, trace, decoded, step, loc, keep, result, mem⟩ :=
      returnBadKey (path.mapped mapped ex.2) ex regs saved live.1
        (by rw [link]; decide) inputs.guard
    rw [← pc] at trace
    have s8 : u.regs 24 = w.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨u, .checked (path.trans (trace.tail step)), loc.trans link, result,
      live.restored keep, s8.trans one, .of_restored keep, mem.symm ▸ inputs,
      mem.symm ▸ .frame frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
