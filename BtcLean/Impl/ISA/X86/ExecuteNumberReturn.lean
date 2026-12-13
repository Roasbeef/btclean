import BtcLean.Impl.ISA.X86.ExecuteNumberEncode
import BtcLean.Impl.ISA.RV64.ExecuteNumberReturn

/-!
  # The x86-64 PushInt return to dispatchOpcode

  The linked continuation writes the same byte and slice as RV64.
  Stack separation preserves the saved base pointer and return link.

  Checked claims:
  * The first stack item names the encoded byte at depth one.
  * The checked return restores the dispatcher frame and the linked
    continuation after the call to PushInt.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (numbered numbered_read pushedNumber_framed
  pushedNumber_fields pushedNumber_read numberByte)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The main stack contains a single item, with the correct byte at
the address named in the item header. -/
theorem numbered_fields (storage : ByteStorage p protect sp buf)
    (engine : Span protect vm 440) (item : Span protect main 24)
    (sep : DisjointRead main 24 vm 440) (header : SliceAt m (vm + 288) main 0 1003)
    (hi : n ≤ 16) :
    let out := numbered m vm main buf n
    SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf 1 9 ∧
      readLE out buf 1 = BitVec.ofNat 64 n := by
  obtain ⟨head, slice⟩ := pushedNumber_fields _ buf
    (storage.empty engine header (BitVec.ofNat 64 n)) sep
  have depth := (storage.apart engine).flip.storeField 296 8 (by decide)
  exact ⟨head, slice, (pushedNumber_read depth (storage.apart item).flip _).trans
    (numberByte m buf hi)⟩

/-- PushInt stores the one-byte magnitude, appends its slice and
returns to the dispatcher with the saved frame pointer. -/
theorem finishNumber (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (code : Span protect btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (safe : DisjointRead vm 440 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (slot : DisjointRead main 24 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (read : UserSpan p.readable sp 192)
    (frame : DisjointRead sp 192 vm 440) (away : DisjointRead sp 192 main 24)
    (engine : Span protect vm 440) (load : UserSpan p.readable vm 440)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable main 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdAMD64Barrier 4)
    (flag : Span protect btcdAMD64Barrier 4) (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (storage : ByteStorage p protect sp buf) (stack : r 4 = sp + 8) (ptr : r 0 = buf)
    (saved : readLE m (sp + 112) 8 = bp)
    (link : readLE m (sp + 120) 8 = btcdAMD64DispatchOpcodeBase + 485)
    (recv : readLE m (sp + 128) 8 = vm + 288)
    (value : readLE m (sp + 136) 8 = BitVec.ofNat 64 n)
    (empty : SliceAt m (vm + 288) main 0 1003) (lo : 0 < n) (hi : n ≤ 16) :
    Returns p ⟨btcdAMD64PushIntBase + 55, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 485 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = numbered m vm main buf n) := by
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, run, dest, top, _, g, seg, l, u, array, receiver, depth,
    data, len, cap, mem⟩ :=
    encodeFirst (f := f) (fs := fs) mapped ex code read engine load storage stack ptr recv
      value empty lo hi
  dsimp only at dest top g seg l u array receiver depth data len cap mem
  subst pc heap tls
  have image := mapped.afterStore 1 (BitVec.ofNat 64 n) (storage.apart code)
  obtain ⟨_, ⟨pc, b, flags, heap, tls⟩, push, dest, sp', _, tg, seg, l', u', mem⟩ :=
    pushNumber (f := fl) (fs := fs) image ex safe slot write items engineFlag slotFlag barrier
      (((storage.apart flag).read_store _ _).trans disabled) receiver array depth data len cap
  dsimp only at dest sp' tg seg l' u' mem
  subst pc heap tls
  have final := (pushedNumber_framed (storeLE 1 m buf (BitVec.ofNat 64 n)) vm main buf).mapped
    slot (image.afterStore 8 1 (safe.storeField 296 8 (by decide)))
  have kept (off : Nat) (fits : off + 8 ≤ 192) :=
    numbered_read (storage.frame.field off 8 fits)
      ((frame.flip.storeField 296 8 (by decide)).field off 8 fits)
      (away.flip.field off 8 fits) m n
  obtain ⟨before, t, tail, ret, last, pc, rsp, base, thread, segment, low, high, eq⟩ :=
    leavePushInt (f := flags) (fs := fs) final ex read (sp'.trans top)
      ((kept 112 (by decide)).trans saved) ((kept 120 (by decide)).trans link)
  exact ⟨before, t, run.trans (push.trans tail), ret, last, pc, rsp, base,
    thread.trans (tg.trans g), segment, low.trans (l'.trans l), high.trans (u'.trans u), eq⟩

end BtcLean.Impl.ISA.X86.Execute
