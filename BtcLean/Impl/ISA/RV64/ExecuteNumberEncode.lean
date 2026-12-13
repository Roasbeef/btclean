import BtcLean.Impl.ISA.RV64.ExecuteNumberCall

/-!
  # The RV64 PushInt continuation after makeslice

  The allocator supplies storage with arbitrary contents. The
  encoder writes one byte into that storage before it reloads
  the receiver and tests the main stack capacity.

  Checked claims:
  * The live number and stack slots survive the first byte store.
  * The append branch sees capacity nine, length one and the fresh
    pointer.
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

/-- The byte buffer is readable and writable at its first byte. -/
theorem ByteStorage.access (h : ByteStorage p protect sp buf) :
    DataAccess p.readable buf 1 ∧ DataAccess p.writable buf 1 := by
  refine ⟨⟨Nat.mod_one _, ?_⟩, ⟨Nat.mod_one _, ?_⟩⟩
  · simpa using h.1.2.1.field 0 1 (by decide)
  simpa using h.2.1.field 0 1 (by decide)

/-- The first byte misses every protected region. -/
theorem ByteStorage.apart {a : Word} {k : Nat} (h : ByteStorage p protect sp buf)
    (region : Span protect a k) : DisjointRead buf 1 a k := by
  simpa using (h.1.apart region).flip.storeField 0 1 (by decide)

/-- The first byte also misses the whole PushInt frame and argument slots. -/
theorem ByteStorage.frame (h : ByteStorage p protect sp buf) : DisjointRead buf 1 sp 144 := by
  simpa using h.2.2.storeField 0 1 (by decide)

/-- Reading the original empty stack header after the byte store
still gives the same pointer, length and capacity. -/
theorem ByteStorage.empty (h : ByteStorage p protect sp buf)
    (engine : Span protect vm 440) (header : SliceAt m (vm + 288) main 0 1003)
    (value : Word) : SliceAt (storeLE 1 m buf value) (vm + 288) main 0 1003 := by
  have sep := h.apart engine
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    (sep.field 288 8 (by decide)).read_store, (sep.field 296 8 (by decide)).read_store,
    (sep.field 304 8 (by decide)).read_store] at header ⊢
  exact header

/-- From makeslice's return address through the linked capacity test,
PushInt stores the encoded number and prepares the first stack item. -/
theorem encodeFirst (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (code : Span protect btcdRV64PushIntBase btcdRV64PushInt.size)
    (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (engine : Span protect vm 440) (load : Span p.readable vm 440)
    (aligned : vm.toNat % 8 = 0)
    (storage : ByteStorage p protect sp buf) (stack : r 2 = sp) (ptr : r 10 = buf)
    (saved : readLE m (sp + 104) 8 = BitVec.ofNat 64 n)
    (recv : readLE m (sp + 128) 8 = vm + 288)
    (value : readLE m (sp + 136) 8 = BitVec.ofNat 64 n)
    (empty : SliceAt m (vm + 288) main 0 1003) (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 174 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm + 288 ∧ t.regs 9 = main ∧ t.regs 11 = 1 ∧
      t.regs 5 = buf ∧ t.regs 6 = 1 ∧ t.regs 7 = 9 ∧
      t.mem = storeLE 1 m buf (BitVec.ofNat 64 n)) := by
  have safe := storage.apart code
  have after := mapped.afterStore 1 (BitVec.ofNat 64 n) safe
  obtain ⟨⟨pc, a, heap⟩, run, addr, top, thread, data, cap, len, mem⟩ :=
    encodeNumber mapped ex safe storage.access.2
      (Spend.rvSlot read align (by decide) (by decide) (by decide)) stack ptr saved lo hi
  dsimp only at addr top thread data cap len mem
  subst pc heap
  obtain ⟨⟨pc, b, heap⟩, next, addr, sp', g', receiver, buf', one, size, mem⟩ :=
    numberSlice after ex read align storage.access.1 top data cap len (numberByte m buf hi)
      (((storage.frame.field 136 8 (by decide)).read_store _ _).trans value)
      (((storage.frame.field 128 8 (by decide)).read_store _ _).trans recv) hi
  dsimp only at addr sp' g' receiver buf' one size mem
  subst pc heap
  obtain ⟨t, tail, pc, stack', tg, array, dest, depth, slice, count, capacity, same⟩ :=
    numberRoom after ex load aligned receiver (storage.empty engine empty _)
  exact ⟨t, run.trans (next.trans tail), pc, stack'.trans sp', tg.trans (g'.trans thread),
    dest, array, depth, slice.trans buf', count.trans one, capacity.trans size, same⟩

end BtcLean.Impl.ISA.RV64.Execute
