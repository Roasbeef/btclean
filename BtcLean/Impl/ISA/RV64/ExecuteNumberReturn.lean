import BtcLean.Impl.ISA.RV64.ExecuteNumberEncode

/-!
  # The RV64 PushInt return for a small positive number

  The returned memory identifies all three updates. The client
  writes the byte, increases the stack depth and installs the item
  header. The frame and storage separation properties connect
  these stores to the final loads.

  Checked claims:
  * At return the depth is one and the only item points to the
    newly encoded byte.
  * The linked epilogue restores the dispatcher stack and link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat}

/-- The complete change to the allocator's result on the positive path. -/
def numbered (m : Memory) (vm main buf : Word) (n : Nat) : Memory :=
  pushedNumber (storeLE 1 m buf (BitVec.ofNat 64 n)) vm main buf

/-- Outside the payload, the depth field and the first item, every
read sees the value returned by the allocator. -/
theorem numbered_read {a : Word} {k : Nat}
    (payload : DisjointRead buf 1 a k) (depth : DisjointRead (vm + 296) 8 a k)
    (item : DisjointRead main 24 a k) (m : Memory) (n : Nat) :
    readLE (numbered m vm main buf n) a k = readLE m a k :=
  (pushedNumber_read depth item _).trans (payload.read_store _ _)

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

/-- With the saved arguments, link and an empty stack, the linked
PushInt continuation retires a return after appending the item.
All reads and writes use the stated permissions. -/
theorem finishNumber (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (code : Span protect btcdRV64PushIntBase btcdRV64PushInt.size)
    (safe : DisjointRead vm 440 btcdRV64PushIntBase btcdRV64PushInt.size)
    (slot : DisjointRead main 24 btcdRV64PushIntBase btcdRV64PushInt.size)
    (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (frame : DisjointRead sp 144 vm 440) (away : DisjointRead sp 144 main 24)
    (engine : Span protect vm 440) (load : Span p.readable vm 440)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (items : Span p.writable main 24) (itemAlign : main.toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdRV64Barrier 4)
    (flag : Span protect btcdRV64Barrier 4) (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (storage : ByteStorage p protect sp buf) (stack : r 2 = sp) (ptr : r 10 = buf)
    (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (saved : readLE m (sp + 104) 8 = BitVec.ofNat 64 n)
    (recv : readLE m (sp + 128) 8 = vm + 288)
    (value : readLE m (sp + 136) 8 = BitVec.ofNat 64 n)
    (empty : SliceAt m (vm + 288) main 0 1003) (lo : 0 < n) (hi : n ≤ 16) :
    Returns p ⟨btcdRV64PushIntBase + 74, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧
      t.mem = numbered m vm main buf n) := by
  obtain ⟨⟨pc, a, heap⟩, run, dest, top, thread, receiver, array, depth, data, len, cap, mem⟩ :=
    encodeFirst mapped ex code read align engine load aligned storage stack ptr saved recv
      value empty lo hi
  dsimp only at dest top thread receiver array depth data len cap mem
  subst pc heap
  have image := mapped.afterStore 1 (BitVec.ofNat 64 n) (storage.apart code)
  obtain ⟨⟨pc, b, heap⟩, push, dest, sp', tg, mem⟩ :=
    pushNumber image ex safe slot write aligned items itemAlign engineFlag slotFlag barrier
      (((storage.apart flag).read_store _ _).trans disabled) receiver array depth data len cap
  dsimp only at dest sp' tg mem
  subst pc heap
  have final := (pushedNumber_framed (storeLE 1 m buf (BitVec.ofNat 64 n)) vm main buf).mapped
    slot (image.afterStore 8 1 (safe.storeField 296 8 (by decide)))
  have unchanged : readLE (numbered m vm main buf n) sp 8 = ra := by
    have h := numbered_read (storage.frame.field 0 8 (by decide))
      ((frame.flip.storeField 296 8 (by decide)).field 0 8 (by decide))
      (away.flip.field 0 8 (by decide)) m n
    simpa using h.trans (by simpa using link)
  have access : DataAccess p.readable sp 8 := ⟨align, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨before, t, tail, ret, last, pc, rsp, g, eq⟩ :=
    leavePushInt final ex (sp'.trans top) unchanged even access
  exact ⟨before, t, run.trans (push.trans tail), ret, last, pc, rsp, g.trans (tg.trans thread), eq⟩

end BtcLean.Impl.ISA.RV64.Execute
