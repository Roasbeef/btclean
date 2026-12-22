import BtcLean.Impl.ISA.X86.EngineWitnessZeroReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigStored
import BtcLean.Impl.ISA.X86.ExecuteEmptyStore

/-!
  # The x86-64 CHECKSIG return after an empty signature

  The key method has returned nil. The reached handler checks capacity,
  updates the main stack, and returns through its original link.

  Checked claims:
  * The handler places a nil slice at index zero and returns nil.
  * The verified stored-result interface is the same as for a failed parse.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- After the direct key check, the handler reaches the dispatcher
with a nil Boolean slice and the original thread and stack link. -/
theorem ZeroEncodingCall.store (call : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (check : CheckSigCall m sig h ⟨op, []⟩ key z a)
    (back : EncodingReturned permissions (checkFrame + 240) t e)
    (orig : SigOrigin a e (btcdFlagArgument flags))
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigStored a e f := by
  obtain ⟨_, vmSaved, _, linkSaved⟩ := call.held pops check back
  obtain ⟨_, pc, frame, _, thread, _, _, _, nil, _⟩ := id back
  have here := pc.trans call.link
  have sp : e.regs 4 = resultSP := frame
  have image := code.handler.after orig.higher.kept
  have setup := env.after orig.higher.kept
  obtain ⟨_, u, path, dest, stack, g, fs, lo, hi, vm, array, depth, mem⟩ :=
    emptyRoom (r := e.regs) (f := e.flags) (fs := e.fsBase) image.1 image.2.1
      sp nil (readable (by decide)) vmSaved (readable (by decide)) orig.header
  rw [← here] at path
  have recv : Allocated permissions live old (window 0) 440 :=
    allocate initial (by decide) (by decide)
  have items : Allocated permissions live old (window 2) 24 :=
    allocate (fun _ h => h.1.trans_le (by decide)) (by decide) (by decide)
  have write : UserSpan permissions.writable (StackPush.slot (window 2) 0) 24 := items.2.1
  obtain ⟨_, v, update, endAt, top, _, th, tls, l, b, effect⟩ :=
    storeEmptyResult (r := u.regs) (f := u.flags) (fs := u.fsBase) (d := 0)
      (Eval.preserve path image.1 image.2.1) image.2.1
      (missesText recv.2.1 image.2.1) (missesText write image.2.1) recv.2.1 write
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      setup.flag (by rw [mem]; exact setup.disabled) vm array depth
  rw [← dest] at update
  rw [mem] at effect
  have bp : readLE v.mem (resultSP + 1048) 8 = a.regs 5 := by
    rw [effect, StackPush.read, orig.saved] <;> apply RV64.EngineWitness.separate <;> decide
  have link : readLE v.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
    rw [effect, StackPush.read, linkSaved] <;> apply RV64.EngineWitness.separate <;> decide
  have trace : CheckedTrace permissions e v := path.trans update
  obtain ⟨last, out, tail, decoded, step, target, rsp, base, goroutine, seg, x, y, heap, ok⟩ :=
    leaveEmptyCheckSig (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve trace image.1 image.2.1) image.2.1 (readable (by decide)) (top.trans stack)
      bp link
  rw [← endAt] at tail
  exact ⟨out, ⟨last, out, trace.trans tail, decoded, step, rfl⟩, target, rsp, base,
    goroutine.trans (th.trans (g.trans (thread.trans call.frame.2.1))),
    seg.trans (tls.trans (fs.trans orig.abi.1)), x.trans (l.trans (lo.trans orig.abi.2.1)),
    y.trans (b.trans (hi.trans orig.abi.2.2)), ok.1, ok.2, heap.trans effect⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
