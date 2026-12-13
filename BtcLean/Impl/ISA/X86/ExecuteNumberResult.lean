import BtcLean.Impl.ISA.X86.ExecuteNumberLive
import BtcLean.Impl.ISA.X86.ExecuteNumberReturn

/-!
  # The first positive push from x86-64 Execute

  A successful makeslice call preserves the live bytes, the Go
  execution context and the suspended caller frames. Its response
  supplies storage with arbitrary contents.

  Checked claims:
  * The PushInt return follows the link in the actual caller frame.
  * For OP_1 through OP_16, a single makeslice response suffices
    for the first push and the dispatcher gets its frame back.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (numbered itemApart)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The allocator supplied a buffer, then PushInt wrote its
first byte and installed the slice on the original main stack. -/
def Numbered (p : Permissions) (protect : Word → Prop) (m : Memory)
    (old vm main bp ra buf : Word) (op : UInt8) (n : Nat) (out : Memory) : Prop :=
  ByteStorage p protect (numberBase old) buf ∧
  ∃ heap, Keeps protect (numberHeap m old vm bp ra op n) heap ∧ out = numbered heap vm main buf n

/-- The dispatcher has recovered its own frame after the checked
PushInt return. -/
def Pushed (p : Permissions) (protect : Word → Prop) (m : Memory)
    (old fs vm main bp ra g buf : Word) (op : UInt8) (n : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64DispatchOpcodeBase + 485 ∧ t.regs 4 = child old + (-64) ∧
  t.regs 5 = child old + 32 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ Numbered p protect m old vm main bp ra buf op n t.mem

/-- At the reachable request, one allocation suffices to execute
the linked PushInt continuation and return to the dispatcher. -/
theorem returnNumber (path : CheckedTrace p start t)
    (call : NumberCall p (numberBase old) fs (r 14) t)
    (mem : t.mem = numberHeap s.mem old vm (r 5) ra op n)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m)
    (code : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (runtime : NumberRuntime p protect respond (numberBase old) fs (r 14) start)
    (lo : 0 < n) (hi : n ≤ 16) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) fs (r 14) buf start u ∧
      Pushed p protect s.mem old fs vm main (r 5) ra (r 14) buf op n u := by
  obtain ⟨⟨pc, a, fl, heap, tls⟩, answer, resume, storage⟩ := runtime t path call
  have ⟨_, rsp, _, thread, segment, low, high, _, link, _⟩ := call
  have ⟨dest, top, _, tg, seg, l, u, keep⟩ := resume
  dsimp only at dest top tg seg l u keep storage
  rw [mem] at keep
  rw [rsp, link] at dest
  rw [rsp] at top
  rw [segment] at seg
  subst pc tls
  have liveNow := regions.kept h free frame keep
  have image := code.after liveNow
  have data := returnedFrame h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have slot : UserSpan p.writable main 24 := by
    simpa [UserSpan] using items.2.1.field 0 24 (by decide)
  obtain ⟨base, back, recv, val⟩ := regions.saved keep
  obtain ⟨_, v, tail, _, last, addr, stack, bp, g, fs', l', u', same⟩ :=
    finishNumber (r := a) (f := fl) (fs := fs) image.1 image.2.1 (image.2.2.1.mono regions.original)
      (data.engine.apart code.2.2.1) (itemApart items code.2.2.1)
      frame.read frame.engine frame.item regions.engine data.engine.1.2.1 data.engine.2.1 slot
      (data.engine.apart env.protectedFlag) (itemApart items env.protectedFlag)
      (env.protectedFlag.mono regions.original) env.flag (env.after liveNow).disabled
      storage top rfl base back recv val (regions.empty h clear frame keep) lo hi
  exact ⟨a 0, v, ⟨t, _, path, call, answer, resume, rfl, storage, tail.tail last⟩,
    addr, stack.trans (number_top old), bp, g.trans (tg.trans thread), fs',
    l'.trans (l.trans low), u'.trans (u.trans high), storage, heap, keep, same⟩

/-- For an empty unlocking script and OP_1 through OP_16, public
Execute returns from the first PushInt after one allocation. -/
theorem firstPushed (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (runtime : NumberRuntime p protect respond (numberBase old) fs (r 14) (invoke s ra)) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) fs (r 14) buf (invoke s ra) u ∧
      Pushed p protect s.mem old fs vm main (r 5) ra (r 14) buf op n u := by
  obtain ⟨_, t, path, call, mem⟩ := firstNumber ret env images ctx code push support elem
    stack free apart frame room size lo hi opcode ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  exact returnNumber path call mem h env push free clear frame regions runtime lo hi

end BtcLean.Impl.ISA.X86.Execute
