import RattleZeroPushRoundTrip
import RattleEmptyResult
import RattleEmptyStore

/-!
  # The result after returning from the key check

  Checked claims:
  * The handler writes a single empty result on the original Go stack.
  * The real RET resumes the opcode dispatcher after 25 processor cycles.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (window separate live old initial)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable allocate)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {op : UInt8} {m : Memory} {sig : List UInt8} {key : BtcLean.Script.Token}
  {h : List UInt8} {a s t e z : State} {flags : BtcLean.Script.Flags}

/-- After the direct key check, the handler reaches the dispatcher
with a nil Boolean slice and the original thread and stack link. -/
theorem zero_push_resume (call : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (check : CheckSigCall m sig h ⟨op, []⟩ key z a)
    (back : EncodingReturned permissions (checkFrame + 240) t e)
    (orig : SigOrigin a e (btcdFlagArgument flags))
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    Segment permissions e (fun k f => k = 25 ∧ SigStored a e f) := by
  obtain ⟨_, vmSaved, _, linkSaved⟩ := call.held pops check back
  obtain ⟨_, pc, frame, _, thread, _, _, _, nil, _⟩ := id back
  have here := pc.trans call.link
  have sp : e.regs 4 = resultSP := frame
  have image := code.handler.after orig.higher.kept
  have setup := env.after orig.higher.kept
  obtain ⟨user, _, u, path, run, tested, dest, stack, g, fs, lo, hi, vm, array, depth, mem⟩ :=
    empty_room (r := e.regs) (f := e.flags) (fs := e.fsBase) image.1 image.2.1
      (by decide) (by decide) sp nil (readable (by decide)) vmSaved
      (readable (by decide)) orig.header
  rw [← here] at path run user
  have recv : Allocated permissions live old (window 0) 440 :=
    allocate initial (by decide) (by decide)
  have items : Allocated permissions live old (window 2) 24 :=
    allocate (fun _ h => h.1.trans_le (by decide)) (by decide) (by decide)
  have write : UserSpan permissions.writable (StackPush.slot (window 2) 0) 24 := items.2.1
  obtain ⟨_, _, v, update, stores, written, endAt, top, _, th, tls, l, b, effect⟩ :=
    store_empty_result (r := u.regs) (f := u.flags) (fs := u.fsBase) (d := 0)
      (Eval.preserve path image.1 image.2.1) image.2.1
      (missesText recv.2.1 image.2.1) (missesText write image.2.1) recv.2.1 write
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      setup.flag (by rw [mem]; exact setup.disabled) (by decide) (by decide) vm array depth
  rw [← dest] at update stores
  rw [mem] at effect
  have bp : readLE v.mem (resultSP + 1048) 8 = a.regs 5 := by
    rw [effect, StackPush.read, orig.saved] <;> apply RV64.EngineWitness.separate <;> decide
  have link : readLE v.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
    rw [effect, StackPush.read, linkSaved] <;> apply RV64.EngineWitness.separate <;> decide
  have trace : CheckedTrace permissions e v := path.trans update
  obtain ⟨_, _, out, tail, finish, ret, n, target, rsp, base, goroutine, seg, x, y, heap, ok⟩ :=
    empty_handler_return (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve trace image.1 image.2.1) image.2.1 (readable (by decide)) (top.trans stack)
      (by decide) bp link
  rw [← endAt] at tail finish ret
  exact ⟨user, _, out, trace.trans tail, Runs.append (Runs.append run stores) finish,
    by rw [tested, written, n], Returns.prepend trace ret, target, rsp, base,
    goroutine.trans (th.trans (g.trans (thread.trans call.frame.2.1))),
    seg.trans (tls.trans (fs.trans orig.abi.1)), x.trans (l.trans (lo.trans orig.abi.2.1)),
    y.trans (b.trans (hi.trans orig.abi.2.2)), ok.1, ok.2, heap.trans effect⟩

#assert_axioms zero_push_resume

end BtcLean.Impl.ISA.X86.Rattle
