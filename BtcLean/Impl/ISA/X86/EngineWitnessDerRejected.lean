import BtcLean.Impl.ISA.X86.EngineWitnessDerObserved
import BtcLean.Impl.ISA.X86.EngineWitnessEqualReject

/-!
  # The x86-64 public Execute rejection after a signature encoding error

  The remaining three checked epilogues use the error that dispatchOpcode
  forwarded to Step. The same heap box reaches the public caller.

  Checked claims:
  * The final error is non-nil and has the original three fields.
  * The three enclosing callers return through their own saved links.
  * The register state and protected frame satisfy the public ABI.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages

variable {fault : DerFailure} {d q r c p e y result : State} {scratch temp : Memory}
  {sig h : List UInt8}

variable {final : State}

/-- Step, executeLoop and Execute return the same boxed signature error
and restore the caller's thread, stack and Go register state. -/
structure DerRejected (m : Memory) (fault : DerFailure) (result final : State) : Prop where
  /-- All three returns use the actual saved continuations. -/
  path : ∃ a b, Returns permissions result (· = a) ∧ a.pc = btcdAMD64ExecuteLoopBase + 31 ∧
    Returns permissions a (· = b) ∧ b.pc = btcdAMD64ExecuteBase + 48 ∧
    Returns permissions b (· = final)
  /-- The public caller observes the original error and rejection. -/
  observed : DerObserved m fault final false
  /-- The checked epilogues leave memory unchanged. -/
  memory : final.mem = result.mem

/-- The non-nil typed error reaches Execute's original caller through all
three checked returns, without another allocation or service response. -/
theorem DerHandler.reject (returned : DerHandler fault a p y)
    (run : EqualReturns y result) (call : CheckSigCall m sig h signature key z a)
    (images : Images permissions live old m) (drop : DropImages permissions live old m) :
    ∃ final, DerRejected m fault result final := by
  have kept := returned.kept call
  rw [← run.memory] at kept
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨caller, original, outer, base, _, inner, saved, _⟩ := run.saved
  have entry := leaveFailedStep (f := result.flags) (fs := result.fsBase)
    method.1 method.2.1 read (run.pair.1.trans returned.pair.1) run.top saved inner
  rw [← run.pc] at entry
  obtain ⟨q, a, call, ret, step, pc, stack, _, g, fs, lo, hi, mem, tag, obj⟩ := entry
  obtain ⟨r, b, path, decode, last, addr, top, _, tg, tls, l, h, heap, tag', obj'⟩ :=
    leaveFailedLoop (m := a.mem) (f := a.flags) (fs := a.fsBase)
      (by rw [mem]; exact loop.1) loop.2.1 read (tag.trans (run.pair.1.trans returned.pair.1))
      stack (by rw [mem]; exact base) (by rw [mem]; exact outer)
  rw [← pc] at path
  have same := heap.trans mem
  obtain ⟨w, final, tail, dec, exit, dest, sp, bp, thread, seg, low, high, still, typ, data⟩ :=
    leaveWrapper (bp := 0x7318) (ra := 0x5000) (m := b.mem) (f := b.flags) (fs := b.fsBase)
      (by rw [same]; exact wrapper.1) wrapper.2.1 read top (by rw [same]; exact original)
      (by rw [same]; exact caller) (by decide)
  rw [← addr] at tail
  have endMem := still.trans same
  have table := typ.trans (tag'.trans (tag.trans (run.pair.1.trans returned.pair.1)))
  have pointer := data.trans (obj'.trans (obj.trans run.pair.2))
  have object := pointer.trans returned.pair.2
  refine ⟨final, ⟨a, b, ⟨q, a, call, ret, step, rfl⟩, pc, ⟨r, b, path, decode, last, rfl⟩,
    addr, w, final, tail, dec, exit, rfl⟩, ⟨dest, ⟨sp, bp⟩,
    ⟨thread.trans (tg.trans (g.trans run.thread.1)), seg.trans (tls.trans (fs.trans run.thread.2)),
      low.trans (l.trans (lo.trans run.zero.1)), high.trans (h.trans (hi.trans run.zero.2))⟩,
    ⟨table, object⟩, ?_, ?_, ?_, ?_⟩, endMem⟩
  · rw [table]; decide
  · rw [endMem]
    exact (drop.table.after kept).1
  · rw [endMem, run.memory, object]
    exact returned.fields
  rw [endMem]
  exact kept

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
