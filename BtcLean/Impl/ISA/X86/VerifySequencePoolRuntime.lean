import BtcLean.Impl.ISA.X86.VerifySequencePoolAdd
import BtcLean.Impl.ISA.X86.VerifyStackExcessRuntime

/-!
  # Constructing the x86-64 push-sequence runtime

  Every runtime premise follows from the locking call's original
  memory and the represented tokens. The same responses cover
  ordinary completion and the first excess depth. No result or
  high-level execution is supplied to the service.

  Checked claims:
  * Every reached reader and insertion has its required reply.
  * Reader and caller cleanup work on both interpreter returns.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t : State} {data stop stack : Word} {h next : Mark}
  {bytes tail rest : List UInt8} {tokens : List Script.Token} {op : UInt8}
  {token : Script.Token}

variable {r : Nat → Word} {m : Memory}

/-- A zero counter and resolved import suffice for either
interpreter invocation on an initially empty stack. -/
theorem interpreterAt {link script record : Word} (supply : Supply s.mem 0)
    (call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 r link script record s)
    (site : record = 2176 ∨ record = 2304)
    (err : r 9 = 0x4000) (seq : Spend.PushSequence bytes tokens) (limit : tokens.length ≤ 1001) :
    Eval.Payload.Sequence.Runtime permissions live respond 0 move sp low 0x6000 (r 9)
      0xc0ffee (0 + coreAMD64VerifyScriptBase + link) data stop s.regs s.flags s.mem
      bytes tokens := by
  have start : Supply (⟨0 + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ :
      State).mem 0 := supply
  refine ⟨firstRead _, ?_, ?_, ?_, ?_⟩
  · intro token more eq
    have size := (seq.bounds token (by simp [eq])).2
    exact ⟨start.allocations size, supply.firstLibraryAt call.2.2.2.2.2.2.2.2.2.2.1 site err⟩
  · intro h _ path _ _ larger
    exact (history start seq limit path).growth larger _
  · intro h op tail token rest buf loaded path input parse read _ _
    have layout := history start seq limit path
    obtain ⟨depth, size, _⟩ := layout.remaining input parse
    obtain ⟨rfl, ready⟩ := layout.counter.loaded layout.buffer size read
    exact layout.insert depth size ready (max_le layout.small size)
  intro h _ _ _ _ _
  exact readerRelease _ _

/-- From a zero counter and resolved import, every call along the
checked sequence has an explicit response up to depth 1,001. -/
theorem interpreter (supply : Supply s.mem 0)
    (call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 r 523 (r 6) 2304 s)
    (err : r 9 = 0x4000) (seq : Spend.PushSequence bytes tokens) (limit : tokens.length ≤ 1001) :
    Eval.Payload.Sequence.Runtime permissions live respond 0 move sp low 0x6000 (r 9)
      0xc0ffee (0 + coreAMD64VerifyScriptBase + 523) data stop s.regs s.flags s.mem
      bytes tokens :=
  interpreterAt supply call (.inr rfl) err seq limit

/-- The same entry and responder satisfy the ordinary and excess
contracts. Each applies to its own reached interpreter and stack releases. -/
theorem runtime (supply : Supply m 0) (err : r 9 = 0x4000)
    (seq : Spend.PushSequence bytes tokens) (limit : tokens.length ≤ 1001) :
    SequenceRuntime permissions live live respond 0 move sp low 0x6000 0xc0ffee data stop
      r .unknown m bytes tokens ∧
    ExcessRuntime permissions live live respond 0 move sp low 0x6000 0xc0ffee data stop
      r .unknown m bytes tokens := by
  constructor
  · intro s trace call
    exact ⟨interpreter (s := s) (supply.frame (fun _ h => trace.frame h)) call err seq limit,
      fun _ _ items _ t _ _ _ => stackReleases items t⟩
  intro s trace call
  refine ⟨interpreter (s := s) (supply.frame (fun _ h => trace.frame h)) call err seq limit, ?_,
    fun _ _ items _ t _ _ _ => stackReleases items t⟩
  intro _ _ _ _ _ _ _ t _ _ _
  exact readerRelease _ t

end BtcLean.Impl.ISA.X86.Verify.SequencePool
