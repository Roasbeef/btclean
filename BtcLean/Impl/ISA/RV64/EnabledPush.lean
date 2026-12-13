import BtcLean.Impl.ISA.RV64.PublishPair

/-!
  # Publishing a push with the RV64 write barrier enabled

  Checked claims:
  * Direct pushes reload their width from the protected record.
  * Length-prefixed pushes retain their computed slice pointer,
    including for empty slices.
  * With the receiver protected, both calls to the two-word barrier precede
    the respective pointer stores. Both paths restore the caller and
    return true after any required flushes.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

variable {respond : State → Option State} {guard : Word → Prop}

section

variable (r : Nat → Word) (m : Memory) (data : Word)
    (pos size cap n : Nat) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (table : DisjointRead (r 10) 88 (r 5 + 24) 8)
    (reload : readLE m (r 5 + 24) 8 = word (n + 1))
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : n ≤ size - (pos + 1))
    (cursor : r 6 = word pos) (base : r 18 = data + word pos)
    (width : r 19 = word (n + 1)) (space : r 20 = word (cap - pos))
    (obj : Span guard (r 10) 88)
    (image : Span guard btcdRV64NextBase btcdRV64Next.size)
    (barrier : Span guard btcdRV64Barrier 4)
    (back : Span guard (frame sp) 8)
    (record : Span guard (r 5 + 24) 8)
    (ready : Pair.Two respond guard false (storeLE 4 m (r 10 + 28) (word (pos + 1 + n)))
      (r 2) (r 27) (r 10) (r 5) n (cap - (pos + 1)))

include r m data pos size cap n ra sp mapped text slot saved stack aligned flag enabled table
  reload lt fits bound full cursor base width space obj image barrier back record ready

/-- A complete direct push restores the caller with the slice installed
and the cursor of a separately protected processor in bounds. -/
theorem enabledDirect_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase + 236, r, m⟩ (fun t =>
      (t.pc = ra ∧ t.regs 1 = ra ∧
       t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       let expected := (pushMemory m (r 10) (r 5) data (pos + 1) n cap)
       SameReceiver (r 10) expected t.mem ∧ Keeps guard expected t.mem) ∧
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 10) 88 a 8) m t.mem (r 27)) := by
  obtain ⟨⟨pc, v, mem⟩, path, eq, updated, r2, r27, r10, r5, r18, r20⟩ :=
    testDirect r m pos n mapped text flag enabled
      cursor width
  dsimp only at eq updated r2 r27 r10 r5 r18 r20
  subst pc mem
  let heap := storeLE 4 m (r 10 + 28) (word (pos + 1 + n))
  have code : Text.Mapped btcdRV64NextBase btcdRV64Next heap := mapped_store text (by decide) mapped
  have raSlot : readLE heap (frame sp) 8 = ra :=
    ((slot.storeField 28 4 (by decide)).read_store _ _).trans saved
  have old : readLE heap btcdRV64Barrier 4 = readLE m btcdRV64Barrier 4 :=
    (flag.storeField 28 4 (by decide)).read_store _ _
  apply WithCalls.prepend (Through.native path)
  refine WithCalls.map (Pair.publish_cursor v heap false ra sp (r 5)
    (data + word (pos + 1)) n (cap - (pos + 1)) code image (r10.symm ▸ text)
    (r10.symm ▸ slot) (r2.trans stack) raSlot aligned back
    r5 (by rw [r2, r27, r10]; exact ready) ?_) ?_
  · intro u out same regs
    have onFlag : readLE out btcdRV64Barrier 4 ≠ 0 := by
      rw [same.read barrier, old]
      exact enabled
    have u2 : u 2 = v 2 := regs 2 (by decide) (by decide) (by decide)
    have u27 : u 27 = v 27 := regs 27 (by decide) (by decide) (by decide)
    have u10 : u 10 = r 10 :=
      (show u 10 = v 10 from regs 10 (by decide) (by decide) (by decide)).trans r10
    have u5 : u 5 = r 5 :=
      (show u 5 = v 5 from regs 5 (by decide) (by decide) (by decide)).trans r5
    have u18 : u 18 = r 18 :=
      (show u 18 = v 18 from regs 18 (by decide) (by decide) (by decide)).trans r18
    have u20 : u 20 = r 20 :=
      (show u 20 = v 20 from regs 20 (by decide) (by decide) (by decide)).trans r20
    have wd : readLE out (u 5 + 24) 8 = word (n + 1) := by
      rw [u5, same.read record]
      exact ((table.storeField 28 4 (by decide)).read_store _ _).trans reload
    obtain ⟨t, steps, hit, header, rsp, thread, tok, dataPtr⟩ :=
      sizeDirect u out data pos size cap n (same.mapped image code)
        (u10.symm ▸ text) (u10.symm ▸ flag) onFlag
        (by rw [u10, u5]; exact table) wd
        lt fits bound full (u18.trans base) (u20.trans space)
    rw [u10, u5] at header
    refine ⟨t, steps, hit, ?_, rsp.trans u2, thread.trans u27,
      tok.trans (u10.trans r10.symm), ?_⟩
    · rw [r10]
      exact header
    · exact dataPtr
  · rintro t ⟨⟨exit, link, endSP, thread, ok, out⟩, within⟩
    rw [r10] at out
    rw [r10, r27] at within
    refine ⟨⟨exit, link, endSP, thread.trans r27, ok,
      fun off width fits => out.read (obj.field off width fits), out⟩, ?_⟩
    apply (within obj).prepend
    exact fun _ h => ⟨h, (h.2.storeField 28 4 (by decide)).read_store _ _⟩

/-- A complete direct push installs the exact slice, preserving
protected memory outside the updated fields. -/
theorem enabledDirect :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase + 236, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      let expected := (pushMemory m (r 10) (r 5) data (pos + 1) n cap)
      SameReceiver (r 10) expected t.mem ∧ Keeps guard expected t.mem) := by
  apply WithCalls.map (enabledDirect_cursor r m data pos size cap n ra sp mapped text slot
    saved stack aligned flag enabled table reload lt fits bound full cursor base width space
    obj image barrier back record ready)
  exact fun _ result => result.1

end

section

variable (r : Nat → Word) (m : Memory)
    (pos k cap n : Nat) (ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (limit : cap < 2 ^ 63) (short : n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (cursor : r 6 = word pos) (width : r 19 = -word k)
    (field : r 21 = word n) (space : r 18 = word (cap - (pos + 1 + k)))
    (obj : Span guard (r 10) 88)
    (image : Span guard btcdRV64NextBase btcdRV64Next.size)
    (barrier : Span guard btcdRV64Barrier 4)
    (back : Span guard (frame sp) 8)
    (ready : Pair.Two respond guard true (storeLE 4 m (r 10 + 28) (word (pos + 1 + k + n)))
      (r 2) (r 27) (r 10) (r 5) n (cap - (pos + 1 + k)))

include r m pos k cap n ra sp mapped text slot saved stack aligned flag enabled limit short
  full cursor width field space obj image barrier back ready

/-- A complete prefix push restores the caller with the slice installed
and the cursor of a separately protected processor in bounds. -/
theorem enabledPrefix_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase + 796, r, m⟩ (fun t =>
      (t.pc = ra ∧ t.regs 1 = ra ∧
       t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       let expected := (publishSlice m (r 10) (r 5) (r 9) (pos + 1 + k) n cap)
       SameReceiver (r 10) expected t.mem ∧ Keeps guard expected t.mem) ∧
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 10) 88 a 8) m t.mem (r 27)) := by
  obtain ⟨⟨pc, v, mem⟩, path, eq, updated, r2, r27, r10, r5, r9, r18, r21⟩ :=
    testPrefix r m pos k n mapped text flag enabled
      cursor width field
  dsimp only at eq updated r2 r27 r10 r5 r9 r18 r21
  subst pc mem
  let heap := storeLE 4 m (r 10 + 28) (word (pos + 1 + k + n))
  have code : Text.Mapped btcdRV64NextBase btcdRV64Next heap := mapped_store text (by decide) mapped
  have raSlot : readLE heap (frame sp) 8 = ra :=
    ((slot.storeField 28 4 (by decide)).read_store _ _).trans saved
  have old : readLE heap btcdRV64Barrier 4 = readLE m btcdRV64Barrier 4 :=
    (flag.storeField 28 4 (by decide)).read_store _ _
  apply WithCalls.prepend (Through.native path)
  refine WithCalls.map (Pair.publish_cursor v heap true ra sp (r 5)
    (r 9) n (cap - (pos + 1 + k)) code image (r10.symm ▸ text)
    (r10.symm ▸ slot) (r2.trans stack) raSlot aligned back
    r5 (by rw [r2, r27, r10]; exact ready) ?_) ?_
  · intro u out same regs
    have onFlag : readLE out btcdRV64Barrier 4 ≠ 0 := by
      rw [same.read barrier, old]
      exact enabled
    have u2 : u 2 = v 2 := regs 2 (by decide) (by decide) (by decide)
    have u27 : u 27 = v 27 := regs 27 (by decide) (by decide) (by decide)
    have u10 : u 10 = r 10 :=
      (show u 10 = v 10 from regs 10 (by decide) (by decide) (by decide)).trans r10
    have u5 : u 5 = r 5 :=
      (show u 5 = v 5 from regs 5 (by decide) (by decide) (by decide)).trans r5
    have u9 : u 9 = r 9 :=
      (show u 9 = v 9 from regs 9 (by decide) (by decide) (by decide)).trans r9
    have u18 : u 18 = r 18 :=
      (show u 18 = v 18 from regs 18 (by decide) (by decide) (by decide)).trans r18
    have u21 : u 21 = r 21 :=
      (show u 21 = v 21 from regs 21 (by decide) (by decide) (by decide)).trans r21
    obtain ⟨t, steps, hit, header, rsp, thread, tok, dataPtr⟩ :=
      sizePrefix u out pos k cap n (same.mapped image code)
        (u10.symm ▸ text) (u10.symm ▸ flag) onFlag
        limit (by omega) full (u21.trans field) (u18.trans space)
    rw [u10, u5] at header
    refine ⟨t, steps, hit, ?_, rsp.trans u2, thread.trans u27,
      tok.trans (u10.trans r10.symm), ?_⟩
    · rw [r10]
      exact header
    · exact dataPtr.trans u9
  · rintro t ⟨⟨exit, link, endSP, thread, ok, out⟩, within⟩
    rw [r10] at out
    rw [r10, r27] at within
    refine ⟨⟨exit, link, endSP, thread.trans r27, ok,
      fun off width fits => out.read (obj.field off width fits), out⟩, ?_⟩
    apply (within obj).prepend
    exact fun _ h => ⟨h, (h.2.storeField 28 4 (by decide)).read_store _ _⟩

/-- A complete length-prefixed push installs the exact slice, preserving
protected memory outside the updated fields. -/
theorem enabledPrefix :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase + 796, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      let expected := (publishSlice m (r 10) (r 5) (r 9) (pos + 1 + k) n cap)
      SameReceiver (r 10) expected t.mem ∧ Keeps guard expected t.mem) := by
  apply WithCalls.map (enabledPrefix_cursor r m pos k cap n ra sp mapped text slot saved
    stack aligned flag enabled limit short full cursor width field space obj image barrier
    back ready)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next
