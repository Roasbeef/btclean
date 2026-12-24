import BtcLean.Impl.ISA.X86.VerifyStackCopied

/-!
  # The second interpreter call above any x86-64 stack

  VerifyScript passes the original stack, the locking script and the whole
  flag word to the second interpreter call. The copy stays in its frame.

  Checked claims:
  * The call keeps the original stack, the copy and the caller's inputs.
  * The interpreter receives its complete program and runtime premises.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers)
open Core.SplitScript (src)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk : List UInt8} {tokens : List Script.Token}
  {capacity : Nat} {items : Items} {m : Memory} {empty : Bool} {t u : State}

/-- The words of the copy's header are the region's bounds or three zeros. -/
theorem Retained.spare (h : Retained flags capacity items m u) :
    Output.Header u.mem (sp + 2016) (if flags.p2sh then backup else 0)
      (if flags.p2sh then cell items.length else 0)
      (if flags.p2sh then cell items.length else 0) := by
  have copy := h.copy
  split at copy
  · rename_i enabled
    simp only [ite_eq_left enabled]
    exact copy.header
  rename_i off
  simp only [ite_eq_right off]
  exact copy

/-- The second CALL carries the locking object and the full flag word, and
retains the original stack and the copy. -/
theorem Joined.call (h : Joined flags capacity items (flagMemory m empty sig pk) t u)
    (small : pk.length ≤ 10000) :
    ∃ s, CheckedTrace permissions u s ∧
      EvalCall coreAMD64VerifyScriptBase sp 0x6000 (flagRegisters flags)
        523 (flagRegisters flags 6) 2304 s ∧
      Retained flags capacity items (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part u.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  obtain ⟨tls, _, saved, args, selected, main, reads⟩ := h.args
  have phase := secondWithHeaders (r := flagRegisters flags) (fs := 0x6000) (f := u.flags)
    code ctx.safe ctx.read ctx.write h.regs args main h.main.header h.spare ctx.target ctx.exec
  rw [← h.pc, ← tls] at phase
  obtain ⟨_, s, run, call, writes, witness, bit, link, head, copy, inputs⟩ := phase
  rw [tls] at call
  have path : CheckedTrace permissions u s := run
  have caller : Span live sp 2568 := held (by decide)
  have same : ∀ a k, Protected live low sp (registers 9) a k →
      readLE s.mem a k = readLE (flagMemory m empty sig pk) a k :=
    fun _ _ safe => (writes _ _ (stackPrefix safe.2.2.1 (by decide))).trans (reads _ _ safe)
  refine ⟨s, path, call,
    ⟨call.2.1, call.2.2.2.2.1, saved.after writes, inputs, witness.trans selected, link, same⟩,
    h.main.after head (fun _ _ gap => writes _ _ (gap _ _ caller)),
    ⟨same, fun image ex span => Eval.preserve path (h.frame.2 image ex span) ex⟩,
    h.supply.path path, by rw [bit]; exact h.bit, ?_⟩
  have old := h.copy
  split at old
  · rename_i enabled
    simp only [ite_eq_left enabled] at copy
    rw [ite_eq_left enabled]
    exact old.after copy fun _ _ gap => writes _ _ (gap _ _ caller)
  rename_i off
  simp only [ite_eq_right off] at copy
  rw [ite_eq_right off]
  exact copy

/-- The locking invocation retains both stacks and has the full program,
reader and allocator inputs at the interpreter's entry. -/
structure Lock (flags : Script.Flags) (pk : List UInt8) (capacity : Nat) (items : Items)
    (m : Memory) (s : State) : Prop extends Retained flags capacity items m s where
  /-- The linked caller pushes +523 and names the spent output script. -/
  call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 (flagRegisters flags)
    523 (flagRegisters flags 6) 2304 s
  /-- RDX contains the complete consensus flag word in its low 32 bits. -/
  flagsWord : (s.regs 2).truncate 32 = Spend.coreFlagWord flags
  /-- The second interpreter starts from the installed locking script. -/
  program : Eval.Program permissions s.mem (0 + coreAMD64EvalScriptBase) sp 0x6000 (registers 9)
    0xc0ffee (0 + coreAMD64VerifyScriptBase + 523) s.regs data (data + word pk.length) pk
  /-- The verified reader and allocation resources refer to this invocation. -/
  inputs : Eval.Payload.Inputs permissions live s.mem s.regs (0 + coreAMD64EvalScriptBase)
    sp low 0x6000 (registers 9) 0xc0ffee data pk.length

/-- Every nonempty push sequence leads to the locking script's interpreter
call, with the original stack and the copy that the flags select. -/
theorem lock (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig tokens) (ne : sig ≠ []) (short : sig.length ≤ 3840)
    (limit : tokens.length ≤ 1000) (small : pk.length ≤ 10000) :
    ∃ capacity items t u s, Pushed flags sig pk tokens capacity items m empty t ∧
      Joined flags capacity items (flagMemory m empty sig pk) t u ∧
      CheckedTrace permissions u s ∧
      Lock flags pk capacity items (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨capacity, items, t, first⟩ := pushed (pk := pk) m empty flags seq ne short limit small
  have sized : Sized items := fun item member => by
    have there : item.2 ∈ tokens.map Script.Token.data :=
      first.order ▸ List.mem_map_of_mem member
    obtain ⟨token, held, eq⟩ := List.mem_map.mp there
    rw [← eq]
    exact seq.bounds token held
  have few : items.length ≤ 1000 := by
    have eq := congrArg List.length first.order
    rw [List.length_map, List.length_map] at eq
    omega
  obtain ⟨u, joined⟩ := first.join small sized few
  obtain ⟨s, path, call, state⟩ := joined.call small
  have e := KeyHash.entry seq short small limit
  have res := flagMemory.resources m empty flags sig small
  have ctx := LockFrame.context (r := flagRegisters flags) state.frame e.ctx res e.guards
  have pk := LockFrame.locking (r := flagRegisters flags) state.frame e.lock
    e.pkObject.1 e.pkObject.2 e.pkBytes.1 e.pkBytes.2.1 e.reader
  have prog := pk.forCall (s := s) ctx .refl (fun _ _ _ => rfl) call (.inr rfl)
    (ctx.exec.2 523 (by decide +kernel)).1
  refine ⟨capacity, items, t, u, s, first, joined, path, state, call, ?_, prog, ?_⟩
  · rw [call.2.2.2.2.2.2.2.1]
    change ((Spend.coreFlagWord flags).zeroExtend 64).truncate 32 = _
    simp [BitVec.truncate, BitVec.zeroExtend]
  exact LockFrame.inputs (r := flagRegisters flags) state.frame call e.ctx res e.lock
    e.pkBytes.1 e.pkBytes.2.1 e.pkBytes.2.2 e.reader


end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
