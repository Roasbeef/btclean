import BtcLean.Impl.ISA.X86.VerifyZeroKeyFailureRoute
import BtcLean.Impl.ISA.X86.VerifyStackBackedFailure
import BtcLean.Impl.ISA.X86.VerifyZeroKeyEncodingRoute
import BtcLean.Impl.ISA.X86.VerifyZeroKeyReturn

/-!
  # The public return after a bad signature with an empty key

  Both operands are still on the main stack. The destructor releases
  the nonempty signature, skips the null key and frees the array.

  Checked claims:
  * The caller receives false with the interpreter error unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

open Eval.Payload.Initial (zeroKeyItems)
open Core.StackItems (buffers restrictFresh)

variable {hash signature : List UInt8} {flags : Script.Flags} {array code : Word}
  {s u : State}

/-- The conditional backup releases precede the active signature
delete, the main array release and the public RET. -/
def ZeroKeyErrorReturn (flags : Script.Flags) (signature : List UInt8)
    (array : Word) (u done : State) : Prop :=
  ∃ main back, ToMainZeroKey flags.p2sh signature u main ∧
    main.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      (buffers (zeroKeyItems signature)) main back ∧ Returns permissions back (· = done)

/-- The interpreter returns false with both operands live and a
published status. The verifier releases its stacks and returns
false and that status to its original caller. -/
theorem ZeroKeyOriginal.finishFailure [Core.CallerMemory (BitVec 64)]
    (h : ZeroKeyOriginal flags signature s u.mem)
    (source : Source hash u.mem) (size : hash.length = 20)
    (link : u.pc = coreAMD64VerifyScriptBase + 523) (tls : u.fsBase = 0x6000)
    (restore : GetOp.Restored s.regs u.regs) (no : u.regs 0 = 0)
    (stack : ItemStack permissions live u.mem sp array 4 (zeroKeyItems signature))
    (written : readLE u.mem (registers 9) 4 = code) :
    ∃ done, ZeroKeyErrorReturn flags signature array u done ∧
      Decided (flagRegisters flags) live u.mem sp 0x6000 0x5000 code false done := by
  obtain ⟨main, path, site, frame, route⟩ :=
    h.failedToMain source size link tls restore no stack.header written
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have limit := stack.header.2.2
  rw [BitVec.add_assoc] at limit
  obtain ⟨cap, data⟩ := route.beforeItems (array := array) (capacity := 4) status
    (fun _ => held (a := registers 9) (by decide)) (held (by decide)) limit stack.storage
    stack.fits
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨back, deleted, before, done, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishBacked env site frame.bounds stack.nonempty
      (remainingItems data stack.fits (held (by decide))) cap
      (restrictFresh data.2.2 fun _ hx => .inl hx)
      (stackReleases (array := array) (count := 4) (buffers (zeroKeyItems signature)) main)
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
