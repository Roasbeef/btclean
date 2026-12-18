import BtcLean.Impl.ISA.X86.VerifyUnlockFlagUnlock
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolRuntime

/-!
  # The inherited pair at VerifyScript +324

  The first RET restores both the saved arguments and the caller.
  Its two insertion records determine the allocator position,
  array address and capacity before the P2SH branch.

  Checked claims:
  * Both items and the full flags word remain in the reached state.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.SpendImages
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open VerifyWitness (low)

variable {sig pk : List UInt8} {left right : Script.Token} {empty : Bool}

/-- The verified pair, saved flags, active allocator and incoming
witness argument before testing the P2SH bit. -/
structure FlagStack (flags : Script.Flags) (signature key : List UInt8)
    (ptr address : Word) (m : Memory) (t : State) : Prop where
  /-- The first interpreter returned to the original verifier link. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 324
  /-- The result is the successful scriptSig evaluation. -/
  ok : t.regs 0 = 1
  /-- RSP and RBP identify the original verifier frame. -/
  regs : t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624
  /-- The original flags, witness, scripts and caller saves survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee
    (flagRegisters flags) m t
  /-- The backup header has no allocation yet. -/
  backup : Core.Output.Header t.mem (sp + 2016) 0 0 0
  /-- Both live operands fit exactly in the active allocation. -/
  main : MainStack permissions live t.mem sp (headers 2) 2 [(ptr, signature), (address, key)]
  /-- The intervening allocations occupy only the earlier pool. -/
  earlier : Earlier live [(ptr, signature), (address, key)]
  /-- The service counter records both payload calls. -/
  supply : Supply t.mem 2
  /-- All required external code and data are still present. -/
  frame : LockFrame permissions live low sp (registers 9) m t.mem

/-- The measured first call and service replies yield the full
two-slot state and the exact caller's saved flag word. -/
theorem flagMemory.pair (small : pk.length ≤ 10000)
    (seq : Spend.PushSequence sig [left, right])
    {count : Nat}
    (run : UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) (flagRegisters flags) .unknown
      (flagMemory m empty sig pk) sig array count [(ptr, left.data), (address, right.data)] t) :
    array = headers 2 ∧ count = 2 ∧
      FlagStack flags left.data right.data ptr address (flagMemory m empty sig pk) t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have res := resources m empty flags sig small
  obtain rfl := run.pairCapacity rfl
  obtain ⟨s, back, z, path, start, reached, cleanup, _, ret, pc, tls, abi, yes, header, fit,
    stored, effects, mapped⟩ := run
  obtain ⟨unlocked, top, bp, backup⟩ :=
    start.afterEffects tls abi effects ctx.status res.copy.depth res.frame
  have init : Supply s.mem 0 :=
    (Split.supply (sig := sig) small).frame (fun _ safe => path.frame safe)
  obtain ⟨h, calls, _, here, cap, order, _, ⟨release, site, _⟩, reply, _⟩ := reached
  have layout := history init seq (by simp) calls
  have arrayEq := here.symm.trans (layout.slots.trans (congrArg headers cap))
  have finish := (layout.counter.path release).delete site reply
  rw [order] at finish
  rw [start.1.2.2.2.2.2.1] at header
  rw [arrayEq] at header stored ⊢
  exact ⟨rfl, rfl, pc, yes, ⟨top, bp⟩, unlocked, backup,
    ⟨by simp, fit, header, stored⟩, order ▸ layout.earlier, finish.path (cleanup.tail ret),
    unlocked.2.2.2.2.2.2, fun image ex span =>
      mapped (Eval.preserve path image ex) ex span⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
