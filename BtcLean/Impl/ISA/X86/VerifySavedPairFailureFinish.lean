import BtcLean.Impl.ISA.X86.VerifySavedPairFailureRoute

/-!
  # The original public return with two active operands

  A failing interpreter may leave just the signature and key.
  Both are live through the optional saved releases. The main
  destructor deletes both payloads and all four header slots.

  Checked claims:
  * The public result is zero with the published status unchanged.
  * The caller guard, saved registers and actual return link survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

variable {ptr address : Word} {hash signature key : List UInt8}
  {bound limit code : Word}

/-- The interpreter returns false with two live operands and
a published status. The same verifier releases both stacks as
needed and returns false and that status to its original caller. -/
theorem Original.finishFailure [Core.CallerMemory (BitVec 64)]
    (h : Original flags signature key s u.mem)
    (source : Source hash u.mem) (size : hash.length = 20)
    (link : u.pc = coreAMD64VerifyScriptBase + 523) (tls : u.fsBase = 0x6000)
    (restore : GetOp.Restored s.regs u.regs) (no : u.regs 0 = 0)
    (stack : MainStack permissions live u.mem sp array 4 [(ptr, signature), (address, key)])
    (written : readLE u.mem (registers 9) 4 = code) :
    ∃ done, FailureReturn flags signature key array ptr address u done ∧
      Decided (flagRegisters flags) live u.mem sp 0x6000 0x5000 code false done := by
  obtain ⟨main, path, site, frame, route⟩ :=
    h.failedToMain source size link tls restore no stack.header written
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  obtain ⟨cap, data⟩ := stack.routed route status (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨back, deleted, before, done, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishStack env (fun _ ok => ok) (held (by decide)) site frame.bounds cap stack.nonempty
      stack.fits stack.storage.2.2 stack.storage.2.1 data
      (stackReleases (array := array) (count := 4) [(ptr, signature), (address, key)] main)
  refine ⟨done, ⟨main, back, path, site, deleted, before, done, trace, dec, step, rfl⟩,
    link, tls.trans frame.tls, restored, result, ?_, ?_⟩
  · intro nz
    rw [show flagRegisters flags 9 = registers 9 from rfl,
      same _ _ (held (a := registers 9) (by decide))
      ((status nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status status nz
  intro a k area outside
  exact (same a k area (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a k outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
