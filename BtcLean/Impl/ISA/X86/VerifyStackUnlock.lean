import BtcLean.Impl.ISA.X86.VerifyStackSource
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagStack

/-!
  # The x86-64 verifier after any legal push sequence

  The unlocking script may push any number of nonempty items. The pool
  numbers their payloads, so the array and the allocator's counter follow
  from the number of tokens.

  Checked claims:
  * Every flag word reaches the first interpreter return with the pushed
    items in program order.
  * The caller's memory, the images and the counter are as expected there.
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
open Core.SequencePool (headers Earlier)
open Core.SplitScript (src)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk : List UInt8} {tokens : List Script.Token}
  {capacity : Nat} {items : Items} {m : Memory} {empty : Bool} {t : State}

/-- The checked entry, the first interpreter call and its return with the
pushed items on an owned stack. -/
structure Pushed (flags : Script.Flags) (sig pk : List UInt8) (tokens : List Script.Token)
    (capacity : Nat) (items : Items) (m : Memory) (empty : Bool) (t : State) : Prop where
  /-- The path starts at the entry of VerifyScript. -/
  run : UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
    (src + word sig.length) (flagRegisters flags) .unknown
    (flagMemory m empty sig pk) sig (headers capacity) capacity items t
  /-- The stack has the original payloads in program order. -/
  order : items.map Prod.snd = tokens.map Script.Token.data
  /-- The first interpreter returned to the original verifier link. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 324
  /-- The result is the successful evaluation of the unlocking script. -/
  ok : t.regs 0 = 1
  /-- RSP and RBP identify the original verifier frame. -/
  regs : t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624
  /-- The original flags, witness, scripts and caller saves survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee
    (flagRegisters flags) (flagMemory m empty sig pk) t
  /-- The backup header has no allocation yet. -/
  backup : Output.Header t.mem (sp + 2016) 0 0 0
  /-- The verifier owns the stack. -/
  main : MainStack permissions live t.mem sp (headers capacity) capacity items
  /-- The pool has a header array of this capacity. -/
  few : capacity ≤ 2000
  /-- All payloads lie in the earlier part of the pool. -/
  earlier : Earlier live items
  /-- The service counter records every payload call. -/
  supply : Supply t.mem items.length
  /-- All required external code and data are still present. -/
  frame : LockFrame permissions live low sp (registers 9) (flagMemory m empty sig pk) t.mem

/-- Every nonempty push sequence that fits in the script page and in the
stack limit reaches the first return under every consensus word. -/
theorem pushed (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig tokens) (ne : sig ≠ []) (short : sig.length ≤ 3840)
    (limit : tokens.length ≤ 1000) (small : pk.length ≤ 10000) :
    ∃ capacity items t, Pushed flags sig pk tokens capacity items m empty t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil ne
  have e := KeyHash.entry seq short small limit
  have allowed := KeyHash.flagRegisters.push flags
  have res := flagMemory.resources m empty flags (op :: tail) small
  obtain ⟨_, s, path, start⟩ :=
    reachUnlocking (r := flagRegisters flags) (f := .unknown) e.ctx e.warm rfl allowed.1
  obtain ⟨prog, env, nulls, apart, policy, first⟩ :=
    res.unlockAdmitted e.ctx allowed.2.1 e.unlock e.sigBytes.1 e.sigBytes.2.1 e.sigBytes.2.2
      e.reader path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    exact ⟨e.sigObject.1, e.sigObject.2, e.unlock.object.1.storeField 1984 24 (by decide)⟩
  have init : Supply s.mem 0 :=
    (Split.supply (sig := op :: tail) small).frame (fun _ safe => path.frame safe)
  have runtime := interpreterAt (data := src) (stop := src + word (op :: tail).length)
    init start.1 (.inl rfl) rfl seq (limit.trans (by decide))
  have result := Eval.Payload.returns_sequence prog env nulls apart object
    (short.trans (by decide)) policy seq limit runtime
  dsimp only at result
  rw [first] at result
  obtain ⟨array, count, items, back, run, order, last, t, cleanup, retOp, step, done⟩ := result
  have all : UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word (op :: tail).length) (flagRegisters flags) .unknown
      (flagMemory m empty (op :: tail) pk) (op :: tail) array count items t :=
    ⟨s, back, last, path, start, run, cleanup, retOp, step, done⟩
  have ctx := Split.context (sig := op :: tail) small
  obtain ⟨pc, tls, abi, yes, header, fit, stored, effects, mapped⟩ := done
  obtain ⟨unlocked, top, bp, spare⟩ :=
    start.afterEffects tls abi effects ctx.status res.copy.depth res.frame
  obtain ⟨h, calls, _, here, cap, listed, _, ⟨release, site, _⟩, reply, _⟩ := run
  have layout := history init seq (limit.trans (by decide)) calls
  have arrayEq := here.symm.trans (layout.slots.trans (congrArg headers cap))
  have finish := (layout.counter.path release).delete site reply
  rw [listed] at finish
  rw [start.1.2.2.2.2.2.1] at header
  subst arrayEq
  have full : items ≠ [] := by
    rintro rfl
    have none : tokens = [] := by simpa using order.symm
    exact List.cons_ne_nil _ _ (seq.nil_iff.mpr none)
  exact ⟨count, items, t, all, order, pc, yes, ⟨top, bp⟩, unlocked, spare,
    ⟨full, fit, header, stored⟩, cap ▸ layout.bound, listed ▸ layout.earlier,
    finish.path (cleanup.tail step), unlocked.2.2.2.2.2.2, fun image ex span =>
      mapped (Eval.preserve path image ex) ex span⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
