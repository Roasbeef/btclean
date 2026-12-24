import BtcLean.Impl.ISA.RV64.VerifyScriptAtChecker

/-!
  # The outcome of the encoding checks for any script code

  A refused signature makes the helper free its script code and return zero.
  The caller finds the status 23 for the DER error.

  Checked claims:
  * The helper follows the reference encoding check in both directions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable imageIndex)
open VerifyWitness (sp)
open Verify (child)
open Scan (Framed)
open KeyHash (StackRoom GlobalRegs checkFrame deleteScratch encodingInside signatureSpills_first
  payloadInput keySpills keySpills_frame returnKeyEncoding deleteFrames)
open KeyHash.Bip66 (argument allowed report Caller Linked Returned returns_encoding rule_result
  keyEncoding)
open ScriptDelete (Steps)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory} {array version buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- A refused signature has returned zero with the DER error. -/
structure BadEncoding (flags : Flags) (signature : List UInt8) (r : Nat → Word)
    (s t : State) : Prop where
  /-- The path ends in a decoded and checked return. -/
  path : ∃ u, Steps s u ∧ Returns permissions u (· = t)
  /-- Control is at the caller's link. -/
  pc : t.pc = r 1
  /-- The registers outside the volatile set are restored. -/
  restored : GetOp.Restored r t.regs
  /-- The helper reports a failure. -/
  failed : t.regs 10 = 0
  /-- The reference check reports the same error. -/
  reason : BtcLean.Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer
  /-- The status word holds the DER error. -/
  status : (readLE t.mem 0x4000 4).truncate 32 = 23
  /-- Besides the status only spare memory has changed. -/
  writes : ∃ heap, Framed s.mem heap deleteScratch 336 ∧ t.mem = storeLE 4 heap 0x4000 23

/-- A refusal frees the script code and returns to the caller. -/
theorem Tested.reject (h : Tested flags version script code signature key buffer ptr address array
    r s t) (bad : allowed flags signature = false) (top : r 2 = child sp)
    (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs) :
    ∃ u, BadEncoding flags signature r s u := by
  have loaded := h.memory.image.mapped h.memory.size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, first, sized⟩ := refuse loaded ex (by rw [h.value, bad]; rfl) h.args.1
    h.memory.bound h.memory.count
  rw [← h.pc] at first
  obtain ⟨u, left⟩ := h.memory.leave first sized top even h.args.1 h.args.2.2.2.2.2.1
    (fixed.trans h.globals)
  obtain ⟨heap, writes, final⟩ := h.writes
  rw [bad] at final
  obtain ⟨v, steps, ret⟩ := left.path
  have same := left.mem.trans final
  refine ⟨u, ⟨v, (Steps.checked h.path).trans steps, ret⟩, left.pc, left.restored,
    left.value, by rw [rule_result, bad]; rfl, ?_, heap, writes, same⟩
  rw [same]
  exact (readLE_store32 heap 0x4000 23).trans rfl

/-- The helper reaches the checker exactly for the signatures that the
reference encoding check permits, and otherwise returns its error. -/
theorem ScriptMemory.encodings (memory : ScriptMemory version script code signature key buffer
    ptr address array r s.mem) (pc : s.pc = coreRV64EvalCheckSigBase + 484)
    (args : Args flags version array s.regs) (bound : signature.length ≤ 520)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs) :
    if allowed flags signature then
      ∃ t, AtChecker flags version script code signature key buffer ptr address array r s t
    else ∃ t, BadEncoding flags signature r s t := by
  obtain ⟨t, h⟩ := memory.test pc args bound
  split
  · exact h.enter ‹_›
  exact h.reject (Bool.eq_false_iff.mpr ‹_›) top even fixed

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
