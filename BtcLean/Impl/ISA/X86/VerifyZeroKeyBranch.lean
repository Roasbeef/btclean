import BtcLean.Impl.ISA.X86.VerifyZeroKeyPair

/-!
  # Selecting P2SH backup with an occupied empty key

  The verifier decides from its saved bit. Two physical headers
  count toward the requested size even though the key has no bytes.

  Checked claims:
  * The direct path records zero and continues at +408.
  * The enabled path issues the exact 48-byte request at +1302.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open VerifyWitness (low)
open Core.SplitScript (src)
open BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (headers payload reader Earlier)
open Core.StackItems (Backed Contents withItems)
open Eval.Payload.Initial (WithZeroKey zeroKeyItems Published)
variable {sig pk hash : List UInt8} {left right token : Script.Token} {empty : Bool}

open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages

/-- The actual saved flag word selects the caller's P2SH branch. -/
theorem ZeroKeyStack.selected (h : ZeroKeyStack flags signature m t) :
    (readLE t.mem (sp + 1960#64) 4).truncate 32 &&& 1 = if flags.p2sh then 1 else 0 := by
  rw [h.args.2.2.2.1.2.2.2.1]
  exact (flagRegisters.push flags).2.2

/-- When no backup is needed, VerifyScript retains the pair and
stores zero as its P2SH choice before setting up the second call. -/
theorem ZeroKeyStack.skip
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (off : flags.p2sh = false) :
    ∃ u, CheckedTrace permissions t u ∧ u.pc = coreAMD64VerifyScriptBase + 408 ∧
      u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs ∧
      Framed t.mem u.mem sp 1920 ∧ (readLE u.mem (sp + 1896#64) 4).truncate 32 = 0 := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part t.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  have bit := h.selected
  rw [off] at bit
  have run := skipBackupBit (f := t.flags) (fs := t.fsBase) code
    (stackPrefix ctx.safe (by decide)) ctx.read ctx.write h.regs.1 h.regs.2 h.ok bit ctx.exec
  rw [← h.pc] at run
  obtain ⟨_, u, path, pc, thread, regs, frame, saved⟩ := run
  rw [h.args.2.1] at regs
  exact ⟨u, path, pc, thread.trans h.args.1, regs, frame, saved⟩

/-- The reached two-slot caller invokes the linked allocator with
length 48 under the same P2SH bit loaded from its own frame. -/
theorem ZeroKeyStack.copy
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (onFlag : flags.p2sh = true) :
    ∃ u, SavedPairRequest t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, safe⟩, span⟩ := Split.caller (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have bit := h.selected
  rw [onFlag] at bit
  have run := requestStackCopy (f := t.flags) (fs := t.fsBase) (depth := 2) code
    (stackPrefix safe (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.regs.1 h.regs.2 h.ok bit (by decide) (by decide) h.main.header.1 h.main.header.2.1
    (by decide) ex
  rw [← h.pc] at run
  obtain ⟨_, u, path, target, thread, stack, bp, err, old, arg, link, slot,
    bound, size, flag, kept⟩ := run
  have alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew (flagMemory m empty sig pk) :=
    Core.Legacy.Loader.mapped (i := imageIndex coreAMD64OperatorNewBase) (ordered small)
      rfl (Core.SplitScript.apart (by decide +kernel))
  have exNew := executable (a := coreAMD64OperatorNewBase) (n := coreAMD64OperatorNew.size)
    (by decide) (by decide +kernel)
  have trace : CheckedTrace permissions t u := path
  refine ⟨u, trace, ⟨target, ?_, ?_, stack, by rw [stack]; decide, slot, link, arg⟩,
    thread.trans h.args.1, ⟨bp, err.trans h.args.2.1, old⟩, ⟨bound, size, flag⟩, kept⟩
  · rw [target]
    exact Eval.preserve trace (h.frame.2 alloc exNew (held (by decide +kernel))) exNew
  rw [target]
  exact exNew

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
