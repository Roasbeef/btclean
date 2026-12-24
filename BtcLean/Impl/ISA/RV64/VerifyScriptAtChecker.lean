import BtcLean.Impl.ISA.RV64.VerifyScriptEncoding

/-!
  # The key check and the call of the checker for any script code

  The key check has no consensus rule and always succeeds here. The helper
  then calls the checker's first virtual method.

  Checked claims:
  * Every permitted signature reaches CheckECDSASignature.
  * The method receives both vectors, the script code and the version.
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

omit room in
/-- The checker object still names the linked ECDSA method. -/
theorem checkerCode (h : KeyHash.ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16 ∧
    readLE m (coreRV64TransactionCheckerVTableBase + 16) 8 = coreRV64CheckECDSASignatureBase ∧
    readLE m (coreRV64TransactionCheckerVTableBase + 16 + 48) 8 = 0x64ed34 := by
  have loc : Span KeyHash.staticByte 0x4800 8 := by
    apply EngineWitness.interval (by decide)
    intro x lo hi
    unfold KeyHash.staticByte
    rw [show (0x4800 : Word).toNat = 0x4800 from rfl] at lo hi
    omega
  rw [Tokenizer.Keeps.read h loc]
  exact ⟨EngineWitness.Segment.readFieldWith (i := imageIndex 0x4800)
    (VerifySequenceFixture.ordered size) rfl,
    h.field size rfl (by decide), h.field size rfl (by decide)⟩

/-- Execution stands at the ECDSA checker with every input in place. -/
structure AtChecker (flags : Flags) (version : Word) (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r : Nat → Word) (s t : State) : Prop where
  /-- Both encoding calls lie on this checked path. -/
  path : CheckedTrace permissions s t
  /-- The virtual call has reached its method. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase
  /-- The method receives the original vectors, the script code and the version. -/
  args : CheckerArgs flags version array t.regs
  /-- Both fixed registers are intact. -/
  globals : GlobalRegs s.regs t.regs
  /-- Only spare memory has changed. -/
  writes : Framed s.mem t.mem deleteScratch 336
  /-- Every later input is intact. -/
  memory : ScriptMemory version script code signature key buffer ptr address array r t.mem

/-- A permitted signature reaches the checker through the key check. -/
theorem Tested.enter (h : Tested flags version script code signature key buffer ptr address array
    r s t) (ok : allowed flags signature = true) :
    ∃ u, AtChecker flags version script code signature key buffer ptr address array r s u := by
  have loaded := h.memory.image.mapped h.memory.size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, first, pc₁, link, _, mode, _, _, live, fixed, mem⟩ :=
    callKey loaded ex h.args (by rw [h.value, ok]; rfl)
  rw [← h.pc] at first
  have ready := mem.symm ▸ h.memory
  have mapped := ready.image.mapped ready.size (imageIndex coreRV64CheckPubKeyEncodingBase)
    rfl (by decide +kernel)
  have exKey := executable .keyEncoding (by decide +kernel)
  obtain ⟨b, path, loc, stack, cell, pass, keep, spilled⟩ :=
    keyEncoding mapped exKey live.1 mode (ready.image.field ready.size rfl (by decide)) ready.guard
  rw [← pc₁] at path
  have frame : Framed a.mem b.mem deleteScratch 336 := spilled.symm ▸ keySpills_frame _ a.regs
  have saved : readLE b.mem (checkFrame + -24) 8 = 0xc0ffee ∧
      readLE b.mem (checkFrame + -8) 8 = a.regs 1 := by
    rw [spilled]
    simp (disch := decide) only [keySpills, store64, DisjointRead.read_field,
      Scan.read_eight, true_and]
  have after := ready.after frame spareScratch
  obtain ⟨pre, c, trace, decoded, step, site, restore, one, same⟩ :=
    returnKeyEncoding (path.mapped mapped exKey.2) exKey live.1 (by rw [link]; decide)
      stack cell pass keep saved.1 saved.2 after.guard
  rw [← loc] at trace
  have next := same.symm ▸ after
  have call := next.image.mapped next.size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨vptr, method, _⟩ := checkerCode next.image next.size
  obtain ⟨d, last, pc₂, inputs, fixed₂, mem₂⟩ :=
    callChecker call ex (live.restored restore) one vptr method
  rw [← link, ← site] at last
  obtain ⟨heap, writes, final⟩ := h.writes
  rw [ok] at final
  change t.mem = heap at final
  rw [← final] at writes
  have total : Framed t.mem c.mem deleteScratch 336 := by
    rw [same, ← mem]
    exact frame
  exact ⟨d, ⟨(((h.path.trans first).trans path).trans
      (returned ⟨pre, c, trace, decoded, step, rfl⟩)).trans last, pc₂, inputs,
    ((h.globals.trans fixed).trans (.of_restored restore)).trans fixed₂,
    mem₂.symm ▸ deleteFrames writes total, mem₂.symm ▸ next⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
