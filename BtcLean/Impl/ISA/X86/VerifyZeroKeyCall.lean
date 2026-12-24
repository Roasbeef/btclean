import BtcLean.Impl.ISA.X86.VerifyZeroKeyJoin

/-!
  # Entering the second x86-64 interpreter with an empty key

  The original consensus flag word determines the first backup branch.
  Either path supplies the same two active slots and original scripts to
  the second interpreter at its actual entry.

  Checked claims:
  * The no-copy branch stores zero and leaves the backup header null.
  * The selected path reaches the next CALL with the complete original arguments.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- Without P2SH the caller's spill area ends before either stack.
The saved header retains three zero words at the join. -/
theorem skippedZeroKey
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (off : flags.p2sh = false) :
    ∃ u, ZeroKeyJoined flags signature (flagMemory m empty sig pk) t u := by
  obtain ⟨u, path, pc, tls, regs, writes, bit⟩ := h.skip small off
  have zero := VectorFrame.header writes (separate (by decide) (by decide) (by decide)) h.backup
  have same : Framed u.mem u.mem (sp + 2016) 24 := fun _ _ _ => rfl
  obtain ⟨args, main, frame⟩ := zeroKeyRestored h (Heap.of_framed writes) same tls regs
  have route : ZeroKeyRoute flags.p2sh signature t u := by
    rw [ZeroKeyRoute, off]
    exact path
  refine ⟨u, ⟨args, main, frame, h.supply.path path, ?_, ?_, ?_⟩, route, pc, regs⟩
  · rw [off]
    exact bit
  · rw [off]
    exact zero
  intro onFlag
  rw [off] at onFlag
  contradiction

/-- The saved low bit chooses the exact path from the first return
through the shared instruction at +408. -/
theorem joinZeroKey (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush sig token op) (small : pk.length ≤ 10000) :
    ∃ t u, ZeroKeyUnlocked m empty flags sig pk token t ∧
      ZeroKeyStack flags token.data (flagMemory m empty sig pk) t ∧
      ZeroKeyJoined flags token.data (flagMemory m empty sig pk) t u := by
  obtain ⟨t, run⟩ := flagMemory.unlockZeroKey m empty flags seq small
  have stack := run.stack small
  have start : ∃ u, ZeroKeyJoined flags token.data (flagMemory m empty sig pk) t u := by
    cases enabled : flags.p2sh
    · exact skippedZeroKey stack small enabled
    obtain ⟨s, request⟩ := stack.copy small enabled
    have size := seq.choose_spec.choose_spec.choose_spec.2.2.1
    obtain ⟨_, copies⟩ := bothZeroKey stack small size request
    exact copies.install stack small size enabled
  obtain ⟨u, joined⟩ := start
  exact ⟨t, u, run, stack, joined⟩

/-- The actual second CALL carries the locking object and full
flag word, retaining the active stack and the selected backup. -/
theorem ZeroKeyJoined.call
    (h : ZeroKeyJoined flags signature (flagMemory m empty sig pk) t u)
    (small : pk.length ≤ 10000) :
    ∃ s, CheckedTrace permissions u s ∧
      EvalCall coreAMD64VerifyScriptBase sp 0x6000 (flagRegisters flags)
        523 (flagRegisters flags 6) 2304 s ∧
      ZeroKeyRetained flags signature (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part u.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  obtain ⟨tls, _, saved, args, selected, main, reads⟩ := h.args
  have phase := secondWithHeaders (r := flagRegisters flags) (fs := 0x6000) (f := u.flags)
    code ctx.safe ctx.read ctx.write h.regs args main h.main.header h.backup ctx.target ctx.exec
  rw [← h.pc, ← tls] at phase
  obtain ⟨_, s, run, call, writes, witness, bit, link, head, copy, inputs⟩ := phase
  rw [tls] at call
  have path : CheckedTrace permissions u s := run
  have caller : Span live sp 2568 := held (by decide)
  have same : ∀ a k, Protected live low sp (registers 9) a k →
      readLE s.mem a k = readLE (flagMemory m empty sig pk) a k :=
    fun _ _ safe => (writes _ _ (stackPrefix safe.2.2.1 (by decide))).trans (reads _ _ safe)
  exact ⟨s, path, call,
    ⟨call.2.1, call.2.2.2.2.1, saved.after writes, inputs, witness.trans selected, link, same⟩,
    h.main.after head (fun _ _ gap => writes _ _ (gap _ _ caller)),
    ⟨same, fun image ex span => Eval.preserve path (h.frame.2 image ex span) ex⟩,
    h.supply.path path, by rw [bit]; exact h.bit, copy,
    fun enabled => (h.stored enabled).after caller writes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
