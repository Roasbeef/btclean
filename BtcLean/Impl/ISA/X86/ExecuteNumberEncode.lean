import BtcLean.Impl.ISA.X86.ExecuteNumberCall
import BtcLean.Impl.ISA.X86.ExecuteNumberPush

/-!
  # From the x86-64 allocator response to the first append

  The byte returned by the runtime may have any value. The linked
  encoder overwrites the byte before the sign test reads it.

  Checked claims:
  * The first append uses the allocated address, a one-byte length
    and capacity nine.
  * Only the payload byte has changed at the capacity check.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The linked code encodes one byte, skips the sign extension
and finds room for the first stack element. -/
theorem encodeFirst (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (code : Span protect btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (read : UserSpan p.readable sp 192)
    (engine : Span protect vm 440) (load : UserSpan p.readable vm 440)
    (storage : ByteStorage p protect sp buf) (stack : r 4 = sp + 8) (ptr : r 0 = buf)
    (recv : readLE m (sp + 128) 8 = vm + 288)
    (value : readLE m (sp + 136) 8 = BitVec.ofNat 64 n)
    (empty : SliceAt m (vm + 288) main 0 1003) (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdAMD64PushIntBase + 55, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase + 217 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = main ∧ t.regs 0 = vm + 288 ∧ t.regs 9 = 1 ∧
      t.regs 1 = buf ∧ t.regs 2 = 1 ∧ t.regs 3 = 9 ∧
      t.mem = storeLE 1 m buf (BitVec.ofNat 64 n)) := by
  have safe := storage.apart code
  have after := mapped.afterStore 1 (BitVec.ofNat 64 n) safe
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, addr, top, bp, g, seg, l, u, data, cap, len,
    val, mem⟩ := encodeNumber (f := f) (fs := fs) mapped ex safe storage.access.2 read
      stack ptr value lo hi
  dsimp only at addr top bp g seg l u data cap len val mem
  subst pc heap tls
  obtain ⟨_, ⟨pc, b, flags, heap, tls⟩, next, addr, sp', bp', g', seg, l', u', receiver, buf',
    one, size, mem⟩ :=
    numberSlice (f := fl) (fs := fs) after ex read storage.access.1 top data cap len val
      (RV64.Execute.numberByte m buf hi)
      (((storage.frame.field 128 8 (by decide)).read_store _ _).trans recv) hi
  dsimp only at addr sp' bp' g' seg l' u' receiver buf' one size mem
  subst pc heap tls
  obtain ⟨_, t, tail, pc, stack', base, tg, seg, low, high, array, dest, depth, slice, count,
    capacity, same⟩ :=
    numberRoom (f := flags) (fs := fs) after ex load receiver (storage.empty engine empty _)
  exact ⟨initial, t, run.trans (next.trans tail), pc, stack'.trans sp', base.trans (bp'.trans bp),
    tg.trans (g'.trans g), seg, low.trans (l'.trans l), high.trans (u'.trans u), array, dest, depth,
    slice.trans buf', count.trans one, capacity.trans size, same⟩

end BtcLean.Impl.ISA.X86.Execute
