import BtcLean.Impl.ISA.RV64.VerifyScriptLeave

/-!
  # The signature encoding checks for any script code

  EvalChecksig first calls CheckSignatureEncoding with the signature
  vector, the flag word and the caller's status pointer.

  Checked claims:
  * The call returns the decision of the reference encoding rule.
  * The script code, the vectors and the saved registers are intact.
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

variable [room : StackRoom (BitVec 64)]

omit room in
/-- A finite return is a run of checked instructions. -/
theorem returned (h : Returns permissions s (· = t)) : CheckedTrace permissions s t := by
  obtain ⟨u, _, path, _, step, rfl⟩ := h
  exact path.tail step

variable [supplied : Core.CallerMemory (BitVec 64)]

omit room in
/-- Both encoding routines are in the linked image. -/
theorem encodingCode (image : KeyHash.ScriptImage script m) (size : script.length ≤ 10000) :
    Caller m ∧ Linked m :=
  ⟨⟨image.mapped size (imageIndex coreRV64CheckSignatureEncodingBase) rfl (by decide +kernel),
    executable .signatureEncoding (by decide +kernel)⟩,
    ⟨image.mapped size (imageIndex coreRV64IsValidSignatureEncodingBase) rfl (by decide +kernel),
    executable .strict (by decide +kernel)⟩⟩

/-- The first call has returned with the decision and its status word. -/
structure Tested (flags : Flags) (version : Word) (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r : Nat → Word) (s t : State) : Prop where
  /-- The call and its return consist of checked instructions. -/
  path : CheckedTrace permissions s t
  /-- Control is at the test of the result. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 494
  /-- The result register holds the decision. -/
  value : t.regs 10 = if allowed flags signature then 1 else 0
  /-- The helper's arguments are intact. -/
  args : Args flags version array t.regs
  /-- Both fixed registers are intact. -/
  globals : GlobalRegs s.regs t.regs
  /-- Only spare memory has changed, with the status on a refusal. -/
  writes : ∃ heap, Framed s.mem heap deleteScratch 336 ∧
    t.mem = report heap (allowed flags signature)
  /-- Every later input is intact. -/
  memory : ScriptMemory version script code signature key buffer ptr address array r t.mem

/-- The first call returns the decision for the original signature. -/
theorem ScriptMemory.test (memory : ScriptMemory version script code signature key buffer ptr
    address array r s.mem) (pc : s.pc = coreRV64EvalCheckSigBase + 484)
    (args : Args flags version array s.regs) (bound : signature.length ≤ 520) :
    ∃ t, Tested flags version script code signature key buffer ptr address array r s t := by
  have mapped := memory.image.mapped memory.size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨a, path, loc, link, arg, mode, status, live, globals, mem⟩ :=
    callSignature mapped (executable .checkSig (by decide +kernel)) args
  rw [← pc] at path
  have ready := mem.symm ▸ memory
  obtain ⟨caller, image⟩ := encodingCode ready.image ready.size
  have header := (ready.after (encodingInside (signatureSpills_first _ a.regs))
    spareScratch).header
  have entry := returns_encoding caller image live.1 mode status (arg.symm ▸ header)
    (fun _ => payloadInput ready.store bound) bound
    (ready.image.field ready.size rfl (by decide)) ready.guard (by rw [link]; decide)
  rw [← loc] at entry
  obtain ⟨u, t, run, ret, step, site, keep, _, value, heap, writes, final⟩ := entry
  have next := ready.after writes spareScratch
  have last : ScriptMemory version script code signature key buffer ptr address array r t.mem := by
    rw [final]
    cases allowed flags signature
    · exact next.after (fun _ _ gap => gap.read_store _ _) spareStatus
    exact next
  exact ⟨t, path.trans (returned ⟨u, t, run, ret, step, rfl⟩), site.trans link, value,
    live.restored keep, globals.trans (.of_restored keep), ⟨heap, mem ▸ writes, final⟩, last⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
