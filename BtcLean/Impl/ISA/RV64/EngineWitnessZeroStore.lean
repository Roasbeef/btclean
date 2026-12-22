import BtcLean.Impl.ISA.RV64.EngineWitnessZeroReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessSigStored
import BtcLean.Impl.ISA.RV64.ExecuteEmptyStore

/-!
  # The RV64 CHECKSIG return after an empty signature

  The key method has returned nil. The reached handler checks capacity,
  updates the main stack, and returns through its original link.

  Checked claims:
  * The handler places a nil slice at index zero and returns nil.
  * The verified stored-result interface is the same as for a failed parse.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- After the direct key check, the handler reaches the dispatcher
with a nil Boolean slice and the original thread and stack link. -/
theorem ZeroEncodingCall.store (call : ZeroEncodingCall sig op key s t)
    (pops : CheckSigPopped sig ⟨op, []⟩ key a s) (back : EmptyEncodingBack t e)
    (orig : SigOrigin a e (btcdFlagArgument flags))
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigStored e f := by
  obtain ⟨_, vmSaved, linkSaved⟩ := call.held pops back
  obtain ⟨_, pc, frame, thread, _, nil, _⟩ := id back
  have here := pc.trans call.link
  have sp : e.regs 2 = checkSigSP := by simpa [BitVec.add_assoc] using frame
  have image := code.handler.after orig.kept
  have setup := env.after orig.kept
  obtain ⟨u, path, dest, stack, g, vm, array, depth, mem⟩ :=
    emptyRoom (r := e.regs) image.1 image.2.1 sp nil ⟨by decide, readable (by decide)⟩
      vmSaved (readable (by decide)) (by decide) orig.header
  rw [← here] at path
  have items : Span permissions.writable (StackPush.slot (window 2) 0) 24 :=
    (equalWindow 2 (by decide) 24 (by decide)).2.1
  obtain ⟨v, update, endAt, top, th, effect⟩ := storeEmptyResult
    (path.mapped image.1 image.2.1.2) image.2.1
    (separate (by decide) (by decide +kernel) (by decide))
    (separate (by decide) (by decide +kernel) (by decide))
    (equalWindow 0 (by decide) 440 (by decide)).2.1 (by decide) items (by decide)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) setup.flag
    (mem.symm ▸ setup.disabled) vm array depth
  rw [← dest] at update
  rw [mem] at effect
  have link : readLE v.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
    rw [effect, StackPush.read, linkSaved] <;> apply separate <;> decide
  have trace : CheckedTrace permissions e v := path.trans update
  obtain ⟨last, out, tail, decoded, step, target, rsp, goroutine, heap, ok, value⟩ :=
    leaveEmptyCheckSig (trace.mapped image.1 image.2.1.2) image.2.1
      (top.trans stack) link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← endAt] at tail
  exact ⟨out, ⟨last, out, trace.trans tail, decoded, step, rfl⟩, target, rsp,
    goroutine.trans (th.trans (g.trans (thread.trans call.frame.2))),
    ok, value, heap.trans effect⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
