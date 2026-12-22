import BtcLean.Impl.ISA.X86.EngineWitnessDerHandler
import BtcLean.Impl.ISA.X86.EngineWitnessSigLeave

/-!
  # The x86-64 dispatch returns after a typed script error

  Both return addresses and all saved frame pointers come from the
  charged CHECKSIG dispatch. Neither return writes the interface object.

  Checked claims:
  * The caller image survives the entire nested handler.
  * Both checked RETs forward the original non-nil interface to Step.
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

/-- The original execution image remains available at dispatch resumption. -/
theorem DerHandler.kept (returned : DerHandler fault a p y)
    (call : CheckSigCall m sig h signature key z a) :
    Core.Heap.Preserved live old 296 m y.mem := by
  obtain ⟨⟨_, _, _, _, _, _, entry⟩, _⟩ := call
  exact entry.kept.trans returned.higher.kept

/-- The linked dispatch and executeOpcode returns forward the error
with the caller's three remaining return addresses intact. -/
theorem DerHandler.step (returned : DerHandler fault a p y)
    (call : CheckSigCall m sig h signature key z a)
    (code : DispatchImages permissions live old m) : ∃ result, EqualReturns y result := by
  have kept := returned.kept call
  have dispatch := code.dispatch.after kept
  have execute := code.execute.after kept
  obtain ⟨⟨_, w, _, _, charged, _, entry⟩, _⟩ := call
  have eq := returned.higher.afterCall entry.memory
  obtain ⟨first, link, second, dest⟩ := charged.links (separate (by decide) (by decide) (by decide))
  obtain ⟨thread, tls, lo, hi⟩ := returned.abi
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨x, mid, path, op, jump, addr, rsp, _, g, fs, l, r, mem, tag, obj⟩ :=
    leaveSigDispatch (r := y.regs) (f := y.flags) (fs := y.fsBase)
      dispatch.1 dispatch.2.1 read returned.top.1
      ((eq 32 8 (by decide)).trans first) ((eq 40 8 (by decide)).trans link)
  rw [← returned.pc] at path
  obtain ⟨b, result, via, step, ret, here, stack, bp, tg, seg, low, high, heap, tab, ptr⟩ :=
    leaveOpcode (m := mid.mem) (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (by rw [mem]; exact execute.1) execute.2.1 read rsp
      (by rw [mem]; exact (eq 112 8 (by decide)).trans second)
      (by rw [mem]; exact (eq 120 8 (by decide)).trans dest)
  rw [← addr] at via
  refine ⟨result, ⟨mid, ⟨x, mid, path, op, jump, rfl⟩, addr, b, result, via, step, ret, rfl⟩,
    here, stack, bp, ⟨tg.trans (g.trans thread), seg.trans (fs.trans (tls.trans entry.thread.2))⟩,
    ⟨low.trans (l.trans lo), high.trans (r.trans hi)⟩, ⟨tab.trans tag, ptr.trans obj⟩,
    heap.trans mem, ?_⟩
  rw [heap, mem]
  apply charged.saved.keep
  intro off fit
  simpa [word, BitVec.add_assoc, BitVec.ofNat_add] using eq (368 + off) 8 (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
