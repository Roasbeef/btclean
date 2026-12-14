import BtcLean.Impl.ISA.X86.ExecuteNumberEntry

/-!
  # The first x86-64 number slice

  The positive constant handler reaches PushInt with the number
  decoded by the dispatcher. The checked request to makeslice uses
  a byte element descriptor and the actual saved return address.

  Checked claims:
  * PushInt uses 192 additional stack bytes below the parser frame.
  * The number handler accepts any suffix after its first opcode.
  * The public Execute call reaches the linked allocation request
    with zero length, capacity nine and the original spilled number.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g : Word} {s t : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The low address of the makeslice link inside PushInt. -/
def numberBase (old : Word) : Word := child old - 192

/-- The dispatcher stack pointer is 128 bytes above the link slot. -/
theorem number_top (old : Word) : numberBase old + 128 = child old + (-64) := by
  unfold numberBase
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The extra stack region for the PushInt path. -/
structure NumberStack (p : Permissions) (live : Word → Prop) (old vm main : Word) : Prop where
  /-- The saved links and arguments are readable. -/
  read : UserSpan p.readable (numberBase old) 192
  /-- The saved links and arguments are writable. -/
  write : UserSpan p.writable (numberBase old) 192
  /-- The extra frame misses the live inputs outside the constructor. -/
  outside : ∀ a k, Span live a k → DisjointRead old 296 a k →
    DisjointRead (numberBase old) 192 a k
  /-- The engine lies outside the extra frame. -/
  engine : DisjointRead (numberBase old) 192 vm 440
  /-- The main stack item lies outside the extra frame. -/
  item : DisjointRead (numberBase old) 192 main 24

/-- The extra frame cannot overlap the dispatcher or its callers'
saved words. -/
theorem number_apart (old : Word) : DisjointRead (numberBase old) 192 (child old) 440 := by
  have top : numberBase old + 192 = child old := BitVec.sub_add_cancel _ _
  intro i hi
  rw [← top, BitVec.add_assoc, BitVec.add_comm (numberBase old), BitVec.add_sub_cancel]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change 192 ≤ (192 + i % 2 ^ 64) % 2 ^ 64
  omega

/-- The dispatcher and PushInt stack writes before the first
number allocation. -/
def numberHeap (m : Memory) (old vm bp ra : Word) (op : UInt8) (n : Nat) : Memory :=
  numberFrame (handlerMemory m (child old) vm bp ra op) (numberBase old)
    (child old + 32) (vm + 288) (BitVec.ofNat 64 n)

/-- The additional stack writes keep the original live inputs. -/
theorem numberHeap_kept (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (ra : Word) (op : UInt8) (n : Nat) :
    Preserved live old 296 m (numberHeap s.mem old vm (r 5) ra op n) := by
  have data := returnedFrame h
  intro a k alive sep
  exact (numberFrame_framed _ _ _ _ _ a k (frame.outside _ _ alive sep)).trans
    (handlerMemory_kept free data.kept data.engine (r 5) ra op a k alive sep)


/-- The linked byte slice allocation uses the byte descriptor, a
zero length, capacity nine and a readable link back to PushInt. -/
def NumberCall (p : Permissions) (sp fs g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64MakeSliceBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 112 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = btcdAMD64PushIntBase + 55 ∧
  s.regs 0 = btcdAMD64ByteTypeBase ∧ s.regs 3 = 0 ∧ s.regs 1 = 9 ∧
  Mapped btcdAMD64MakeSliceBase btcdAMD64MakeSlice s.mem ∧
  UserSpan p.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size ∧
  Mapped btcdAMD64ByteTypeBase btcdAMD64ByteType s.mem ∧
  UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size ∧
  readLE s.mem (s.regs 0) 8 = 1

/-- Given the first positive opcode, the allocation request
does not depend on the remaining script bytes. -/
theorem Handler.numberAt {pk : List UInt8}
    (req : Handler (dispatchMemory s.mem (child old) vm (r 5) ra op)
      (child old) fs vm (r 14) op t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n) :
    CheckedArrives p t (fun u => NumberCall p (numberBase old) fs (r 14) u ∧
      u.mem = numberHeap s.mem old vm (r 5) ra op n) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, l, u, ptr, _, byte, _, _, _, mem⟩ := req
  dsimp only at addr top base thread seg l u ptr byte mem
  rw [positiveTarget lo hi opcode] at addr
  subst pc out tls
  have data := returnedFrame h
  have keep := handlerMemory_kept free data.kept data.engine (r 5) ra op
  have image := code.dispatch.after keep
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, dest, stack, saved, tg, seg, low, high,
    recv, val, same⟩ :=
    selectPositive (f := flags) (fs := fs) image.1 image.2.1 data.engine.1.2.1 frame.write
      (top.trans (number_top old).symm) ptr byte lo hi opcode
  dsimp only at dest stack saved tg seg low high recv val same
  subst pc heap tls
  have method := push.after keep
  have nonzero : BitVec.ofNat 64 n ≠ 0 := by
    intro eq
    have value := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
    change n = 0 at value
    omega
  have g := tg.trans thread
  obtain ⟨_, call, path, target, rsp, bp', g', fs', l', h', ty, len, size, endMem⟩ :=
    requestNumber (f := fl) (fs := fs) method.1 method.2.1
      (frame.outside _ _ method.2.2.1 method.2.2.2) frame.write stack (saved.trans base)
      recv val nonzero (by rw [g]; exact frame.outside _ _ ctx.guard ctx.apart)
      (by rw [g]; exact ctx.access.guard) (by rw [g, keep _ _ ctx.guard ctx.apart]; exact room)
  have kept : Preserved live old 296 m call.mem := by
    rw [endMem]
    exact numberHeap_kept h free frame ra op n
  have allocator := support.allocator.after kept
  have desc := elem.after kept
  have stride := Btcd.RiscV.Text.readText (by decide +kernel) desc.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at stride
  have link := (numberFrame_saved (handlerMemory s.mem (child old) vm (r 5) ra op)
    (numberBase old) (child old + 32) (vm + 288) (BitVec.ofNat 64 n)).1
  simp only [show ∀ x : Word, x + 0 = x from BitVec.add_zero] at rsp link
  refine ⟨initial, call, run.trans path, ⟨target, rsp, bp', g'.trans g, fs',
    l'.trans (low.trans l), h'.trans (high.trans u), ?_, ?_, ty, len, size,
    allocator.1, allocator.2.1, desc.1, desc.2.1, ?_⟩, endMem⟩
  · simpa [UserSpan] using frame.read.field 0 8 (by decide)
  · rw [endMem]
    exact link
  rw [ty, stride]
  decide +kernel

/-- The positive opcode selects the linked PushInt call. Its prologue
saves the integer and reaches makeslice with the byte descriptor. -/
theorem Handler.number (req : Handler (dispatchMemory s.mem (child old) vm (r 5) ra op)
      (child old) fs vm (r 14) op t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n) :
    CheckedArrives p t (fun u => NumberCall p (numberBase old) fs (r 14) u ∧
      u.mem = numberHeap s.mem old vm (r 5) ra op n) := by
  exact req.numberAt h ctx code push support elem free frame room lo hi opcode

/-- For OP_1 through OP_16, Execute enters makeslice with the
decoded number and caller links saved in the checked frame. -/
theorem firstNumber (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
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
    (frame : NumberStack p live old vm main)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) :
    CheckedArrives p (invoke s ra) (fun u => NumberCall p (numberBase old) fs (r 14) u ∧
      u.mem = numberHeap s.mem old vm (r 5) ra op n) := by
  obtain ⟨initial, t, run, req⟩ := firstHandler ret env images ctx code stack free apart
    size (by simp) (by simp) (by change op.toNat ≤ 96; omega) ra
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, rest, result⟩ := req.number success ctx code push support elem free frame
    room lo hi opcode
  exact ⟨initial, u, run.trans rest, result⟩


end BtcLean.Impl.ISA.X86.Execute
