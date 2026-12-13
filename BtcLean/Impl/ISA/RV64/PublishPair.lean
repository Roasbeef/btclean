import BtcLean.Impl.ISA.RV64.PushStores

/-!
  # Framing two RV64 pointer updates

  Both push forms install the record, slice bounds and backing
  address in the same order. The intervening bounds checks differ.

  Checked claims:
  * Each enabled call can refill the buffer. The two calls and the
    intervening header writes preserve the return slots and all
    protected bytes outside the changed fields.
-/

namespace BtcLean.Impl.ISA.RV64.Next.Pair

open BtcLean.Impl.Btcd.RiscV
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

variable (r : Nat → Word) (m : Memory) (prefixed : Bool) (ra sp : Word)
    (ptr address : Word) (n remaining : Nat)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Span guard btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (back : Span guard (frame sp) 8)
    (op : incoming r (opcode prefixed) = ptr)
    (ready : Two respond guard prefixed m (r 2) (r 27) (r 10) ptr n remaining)
    (size : ∀ (u : Nat → Word) (out : Memory),
      Keeps guard m out →
      Retains (staged r m (opcode prefixed)) u →
      Arrives ⟨joinPC (opcode prefixed), u, out⟩ (fun t =>
        t.pc = branch (payload prefixed) ∧
        t.mem = header out (r 10) ptr n remaining ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        incoming t.regs (payload prefixed) = address))

include r m prefixed ra sp ptr address n remaining mapped code text slot stack saved aligned
  back op ready size

/-- The two reservations preserve the protected caller fields and leave
the processor cursor in bounds for the next token when the receiver
and pointer chain are protected. -/
theorem publish_cursor :
    Run (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, m⟩ (fun t =>
      (t.pc = ra ∧ t.regs 1 = ra ∧
       t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       Keeps guard (store64 (header m (r 10) ptr n remaining) (r 10 + 48) address) t.mem) ∧
      (Span guard (r 10) 88 →
        CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 10) 88 a 8) m t.mem (r 27))) := by
  obtain ⟨⟨pc, u, out⟩, path, eq, keep, regs, mach, proc, cur, stop, next⟩ :=
    first r m prefixed mapped code (n := n) (remaining := remaining)
      (by rw [op]; exact ready)
  dsimp only at eq keep regs next
  subst pc
  rw [op] at next
  obtain ⟨⟨pc, v, heap⟩, mid, hit, mem, rsp, thread, obj, data⟩ :=
    size u out keep regs
  dsimp only at hit mem rsp thread obj data
  subst pc heap
  have image : Mapped btcdRV64NextBase btcdRV64Next (header out (r 10) ptr n remaining) :=
    mapped_store text (by decide) (mapped_store text (by decide)
      (mapped_store text (by decide) (keep.mapped code mapped)))
  have after := second_cursor v _ prefixed ra sp image code
    (obj.symm ▸ text) (obj.symm ▸ slot) (rsp.trans stack)
    ((readHeader slot _ _ _ _).trans ((keep.read back).trans saved))
    aligned back (machine := mach) (p := proc) (start := cur) (limit := stop)
    (by rw [rsp, thread]; exact next)
  apply WithCalls.prepend (path.trans (Through.native mid))
  apply WithCalls.map after
  rintro t ⟨⟨exit, raEq, endSP, goroutine, ok, final⟩, within⟩
  have cursor : Span guard (r 10) 88 →
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 10) 88 a 8) m t.mem (r 27) := by
    intro covered
    rw [thread, obj] at within
    apply (within covered).prepend
    exact fun _ h => ⟨h.1, (readHeader h.2 _ _ _ _).trans (keep.read h.1)⟩
  refine ⟨⟨exit, raEq, endSP, goroutine.trans thread, ok, ?_⟩, cursor⟩
  rw [obj, data] at final
  have opKeep := keep.store 8 (r 10 + 40) ptr
  have sizeKeep := (opKeep.store 8 (r 10 + 56) (word n)).store 8 (r 10 + 64) (word remaining)
  exact fun a ha => (final a ha).trans (sizeKeep.store 8 _ address a ha)

/-- Given the linked bounds checks between calls, both reservations
complete and the caller returns with precisely the stated updates
on protected memory. -/
theorem publish :
    Run (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Keeps guard (store64 (header m (r 10) ptr n remaining) (r 10 + 48) address) t.mem) := by
  apply WithCalls.map (publish_cursor r m prefixed ra sp ptr address n remaining mapped code
    text slot stack saved aligned back op ready size)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next.Pair
