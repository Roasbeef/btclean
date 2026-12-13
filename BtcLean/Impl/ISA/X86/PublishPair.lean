import BtcLean.Impl.ISA.X86.PushStores

/-!
  # Framing two x86-64 pointer updates

  Both push forms install the record, slice bounds and backing
  address in the same order. The intervening bounds checks differ.

  Checked claims:
  * Each enabled call can refill the buffer. The two calls and the
    intervening header writes preserve the return slots and all
    protected bytes outside the changed fields.
-/

namespace BtcLean.Impl.ISA.X86.Next.Pair

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead Memory readLE readLE_store64 store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected CursorAfter)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {respond : State → Option State} {guard : Word → Prop}

private theorem readHeader {tok a : Word} {k : Nat} (apart : DisjointRead tok 88 a k)
    (m : Memory) (ptr : Word) (n remaining : Nat) :
    readLE (header m tok ptr n remaining) a k = readLE m a k := by
  rw [header, read_lengths apart]
  exact (apart.storeField 40 8 (by decide)).read_store _ _

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (prefixed : Bool) (fs ra sp bp : Word)
    (ptr address : Word) (n remaining : Nat)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra)
    (back : Span guard (sp - 8) 8) (linkSlot : Span guard sp 8)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (record : SavedRecord (opcode prefixed) guard (r 4))
    (op : incoming r m (opcode prefixed) = ptr)
    (ready : Two respond guard prefixed m (r 4) (r 14) fs (r 0) ptr n remaining)
    (size : ∀ (u : Nat → Word) (flags : Flags) (out : Memory),
      Keeps guard m out →
      Retains (resumeRegs (staged r m (opcode prefixed)) m (opcode prefixed)) u →
      u 46 = 0 → u 47 = 0 →
      Arrives ⟨joinPC (opcode prefixed), u, flags, out, fs⟩ (fun t =>
        t.pc = branch (payload prefixed) ∧
        t.mem = header out (r 0) ptr n remaining ∧ t.fsBase = fs ∧
        t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧
        incoming t.regs t.mem (payload prefixed) = address ∧ t.regs 46 = 0 ∧ t.regs 47 = 0))

include r f m prefixed fs ra sp bp ptr address n remaining mapped code text slot ret stack
  saved caller back linkSlot lo hi record op ready size

/-- The two reservations preserve the protected caller fields and leave
the processor cursor in bounds for the next token when the receiver
and pointer chain are protected. -/
theorem publish_cursor :
    Run (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, f, m, fs⟩ (fun t =>
      (t.pc = ra ∧ t.regs 4 = sp + 8 ∧
       t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
       t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
       Keeps guard (store64 (header m (r 0) ptr n remaining) (r 0 + 48) address) t.mem) ∧
      (Span guard (r 0) 88 →
        CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 0) 88 a 8) m t.mem (r 14))) := by
  obtain ⟨⟨pc, u, flags, out, seg⟩, path, eq, keep, regs, tls, low, high,
    mach, proc, cur, stop, next⟩ :=
    first r f m fs prefixed mapped code lo hi record (n := n) (remaining := remaining)
      (by rw [op]; exact ready)
  dsimp only at eq keep regs next tls low high
  subst pc seg
  rw [op] at next
  obtain ⟨⟨pc, v, f₂, heap, seg⟩, mid, hit, mem, segEq, rsp, thread, obj, data, l, h⟩ :=
    size u flags out keep regs low high
  dsimp only at hit mem rsp thread obj data segEq l h
  subst pc heap seg
  have image : Mapped btcdAMD64NextBase btcdAMD64Next (header out (r 0) ptr n remaining) :=
    mapped_store text (by decide) (mapped_store text (by decide)
      (mapped_store text (by decide) (keep.mapped code mapped)))
  have after := second_cursor v f₂ _ prefixed fs ra sp bp image code
    (obj.symm ▸ text) (obj.symm ▸ slot) (obj.symm ▸ ret) (rsp.trans stack)
    ((readHeader slot _ _ _ _).trans ((keep.read back).trans saved))
    ((readHeader ret _ _ _ _).trans ((keep.read linkSlot).trans caller))
    back linkSlot l h (machine := mach) (p := proc) (start := cur) (limit := stop)
    (by rw [rsp, thread]; exact next)
  apply WithCalls.prepend (path.trans (Through.native mid))
  apply WithCalls.map after
  rintro t ⟨⟨exit, endSP, endBP, goroutine, fsEq, low', high', ok, final⟩, within⟩
  have cursor : Span guard (r 0) 88 →
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 0) 88 a 8) m t.mem (r 14) := by
    intro covered
    rw [thread, obj] at within
    apply (within covered).prepend
    exact fun _ h => ⟨h.1, (readHeader h.2 _ _ _ _).trans (keep.read h.1)⟩
  refine ⟨⟨exit, endSP, endBP, goroutine.trans thread, fsEq, low'.trans (l.trans lo.symm),
    high'.trans (h.trans hi.symm), ok, ?_⟩, cursor⟩
  rw [obj, data] at final
  have opKeep := keep.store 8 (r 0 + 40) ptr
  have sizeKeep := (opKeep.store 8 (r 0 + 56) (word n)).store 8 (r 0 + 64) (word remaining)
  exact fun a ha => (final a ha).trans (sizeKeep.store 8 _ address a ha)

/-- Given the linked bounds checks between calls, both reservations
complete and the caller returns with precisely the stated updates
on protected memory. -/
theorem publish :
    Run (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Keeps guard (store64 (header m (r 0) ptr n remaining) (r 0 + 48) address) t.mem) := by
  apply WithCalls.map (publish_cursor r f m prefixed fs ra sp bp ptr address n remaining
    mapped code text slot ret stack saved caller back linkSlot lo hi record op ready size)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next.Pair
