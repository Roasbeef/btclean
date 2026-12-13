import BtcLean.Impl.ISA.X86.PublishPair

/-!
  # Publishing a push with the x86-64 write barrier enabled

  Checked claims:
  * Direct pushes reload their width from the protected record.
  * Length-prefixed pushes retain their computed slice pointer,
    including for empty slices.
  * With the receiver protected, both calls to the two-word barrier precede
    the respective pointer stores. Both paths restore the caller and
    return true after any required flushes.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

variable {respond : State → Option State} {guard : Word → Prop}

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (pos size cap n : Nat) (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (table : DisjointRead (r 0) 88 (r 7 + 24) 8)
    (reload : readLE m (r 7 + 24) 8 = word (n + 1))
    (ptr : r 3 + r 2 = r 7)
    (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (limit : size < 2 ^ 31) (full : n ≤ size - (pos + 1))
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64)
    (base : r 1 = data) (index : r 8 = word pos)
    (len : r 6 = word (n + 1)) (space : r 9 = word (cap - pos))
    (obj : Span guard (r 0) 88)
    (image : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (barrier : Span guard btcdAMD64Barrier 4)
    (back : Span guard (sp - 8) 8) (link : Span guard sp 8)
    (low : r 46 = 0) (high : r 47 = 0)
    (record : Span guard (r 7 + 24) 8)
    (ready : Pair.Two respond guard false (storeLE 4 m (r 0 + 28) (word (pos + 1 + n)))
      (r 4) (r 14) fs (r 0) (r 7) n (cap - (pos + 1)))

include r f m fs data pos size cap n ra sp bp mapped text slot ret saved caller stack flag
  enabled table reload ptr lt fits bound limit full cursor base index len space obj image
  barrier back link low high record ready

/-- A complete direct push restores the caller with the slice installed
and the cursor of a separately protected processor in bounds. -/
theorem enabledDirect_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase + 211, r, f, m, fs⟩
      (fun t =>
      (t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
         t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
         let expected := (pushMemory m (r 0) (r 7) data (pos + 1) n cap)
         SameReceiver (r 0) expected t.mem ∧ Keeps guard expected t.mem) ∧
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 0) 88 a 8) m t.mem (r 14)) := by
  obtain ⟨⟨pc, v, f₁, mem, seg⟩, path, eq, updated, segEq, r4, r14, r0, r7, r1, r8,
    r9, r2, r3, r46, r47⟩ :=
    testDirect r f m fs pos n (by omega) mapped text flag enabled
      cursor len
  dsimp only at eq updated segEq r4 r14 r0 r7 r1 r8 r9 r2 r3 r46 r47
  subst pc mem seg
  let heap := storeLE 4 m (r 0 + 28) (word (pos + 1 + n))
  have code : Mapped btcdAMD64NextBase btcdAMD64Next heap := mapped_store text (by decide) mapped
  have raSlot : readLE heap (sp - 8) 8 = bp :=
    ((slot.storeField 28 4 (by decide)).read_store _ _).trans saved
  have addrSlot : readLE heap sp 8 = ra :=
    ((ret.storeField 28 4 (by decide)).read_store _ _).trans caller
  have old : readLE heap btcdAMD64Barrier 4 = readLE m btcdAMD64Barrier 4 :=
    (flag.storeField 28 4 (by decide)).read_store _ _
  apply WithCalls.prepend (Through.native path)
  refine WithCalls.map (Pair.publish_cursor v f₁ heap false fs ra sp bp (r 7)
    (data + word (pos + 1)) n (cap - (pos + 1)) code image (r0.symm ▸ text)
    (r0.symm ▸ slot) (r0.symm ▸ ret) (r4.trans stack) raSlot addrSlot back link
    (r46.trans low) (r47.trans high)
    (fun h => nomatch h)
    r7 (by rw [r4, r14, r0]; exact ready) ?_) ?_
  · intro u f₂ out same regs lo hi
    have onFlag : readLE out btcdAMD64Barrier 4 ≠ 0 := by
      rw [same.read barrier, old]
      exact enabled
    have u4 : u 4 = v 4 := regs 4 (by decide) (by decide)
    have u14 : u 14 = v 14 := regs 14 (by decide) (by decide)
    have u0 : u 0 = r 0 :=
      (show u 0 = v 0 from regs 0 (by decide) (by decide)).trans r0
    have u7 : u 7 = r 7 :=
      (show u 7 = v 7 from regs 7 (by decide) (by decide)).trans r7
    have u1 : u 1 = r 1 :=
      (show u 1 = v 1 from regs 1 (by decide) (by decide)).trans r1
    have u8 : u 8 = r 8 :=
      (show u 8 = v 8 from regs 8 (by decide) (by decide)).trans r8
    have u9 : u 9 = r 9 :=
      (show u 9 = v 9 from regs 9 (by decide) (by decide)).trans r9
    have u2 : u 2 = r 2 :=
      (show u 2 = v 2 from regs 2 (by decide) (by decide)).trans r2
    have u3 : u 3 = r 3 :=
      (show u 3 = v 3 from regs 3 (by decide) (by decide)).trans r3
    have wd : readLE out (u 7 + 24) 8 = word (n + 1) := by
      rw [u7, same.read record]
      exact ((table.storeField 28 4 (by decide)).read_store _ _).trans reload
    obtain ⟨t, steps, hit, header, tls, rsp, thread, tok, dataPtr, l, h⟩ :=
      sizeDirect u f₂ out fs data pos size cap n (same.mapped image code)
        (u0.symm ▸ text) (u0.symm ▸ flag) onFlag
        (by rw [u0, u7]; exact table) wd (by rw [u3, u2, u7]; exact ptr)
        lt fits bound full (u1.trans base) (u8.trans index) (u9.trans space)
    rw [u0, u7] at header
    refine ⟨t, steps, hit, ?_, tls, rsp.trans u4, thread.trans u14,
      tok.trans (u0.trans r0.symm), ?_, l.trans lo, h.trans hi⟩
    · rw [r0]
      exact header
    · exact dataPtr
  · rintro t ⟨⟨exit, endSP, endBP, thread, tls, l, h, ok, out⟩, within⟩
    rw [r0] at out
    rw [r0, r14] at within
    refine ⟨⟨exit, endSP, endBP, thread.trans r14, tls, l.trans r46, h.trans r47, ok,
      fun off width fits => out.read (obj.field off width fits), out⟩, ?_⟩
    apply (within obj).prepend
    exact fun _ h => ⟨h, (h.2.storeField 28 4 (by decide)).read_store _ _⟩

/-- A complete direct push installs the exact slice, preserving
protected memory outside the updated fields. -/
theorem enabledDirect :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase + 211, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        let expected := (pushMemory m (r 0) (r 7) data (pos + 1) n cap)
        SameReceiver (r 0) expected t.mem ∧ Keeps guard expected t.mem) := by
  apply WithCalls.map (enabledDirect_cursor r f m fs data pos size cap n ra sp bp mapped text
    slot ret saved caller stack flag enabled table reload ptr lt fits bound limit full cursor
    base index len space obj image barrier back link low high record ready)
  exact fun _ result => result.1

end

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs ptr : Word)
    (pos k cap n : Nat) (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (stack : r 4 = frame sp)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (spill : DisjointRead (r 0) 88 (r 4 + 72) 8)
    (reload : readLE m (r 4 + 72) 8 = ptr)
    (limit : cap < 2 ^ 63) (short : pos + 1 + k + n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (cursor : r 13 = ((word pos).truncate 32).zeroExtend 64)
    (width : r 6 = word k) (field : r 15 = word n)
    (space : r 8 = word (cap - (pos + 1 + k)))
    (obj : Span guard (r 0) 88)
    (image : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (barrier : Span guard btcdAMD64Barrier 4)
    (back : Span guard (sp - 8) 8) (link : Span guard sp 8)
    (low : r 46 = 0) (high : r 47 = 0)
    (wordSlot : Span guard (r 4 + 72) 8)
    (ready : Pair.Two respond guard true (storeLE 4 m (r 0 + 28) (word (pos + 1 + k + n)))
      (r 4) (r 14) fs (r 0) ptr n (cap - (pos + 1 + k)))

include r f m fs ptr pos k cap n ra sp bp mapped text slot ret saved caller stack flag
  enabled spill reload limit short full cursor width field space obj image barrier back link
  low high wordSlot ready

/-- A complete prefix push restores the caller with the slice installed
and the cursor of a separately protected processor in bounds. -/
theorem enabledPrefix_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase + 839, r, f, m, fs⟩
      (fun t =>
      (t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
         t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
         let expected := (publishSlice m (r 0) ptr (r 1) (pos + 1 + k) n cap)
         SameReceiver (r 0) expected t.mem ∧ Keeps guard expected t.mem) ∧
      CursorAfter (fun a => Span guard a 8 ∧ DisjointRead (r 0) 88 a 8) m t.mem (r 14)) := by
  obtain ⟨⟨pc, v, f₁, mem, seg⟩, path, eq, updated, segEq, r4, r14, r0, r1, r8, r15, r46, r47⟩ :=
    testPrefix r f m fs pos k n short mapped text flag enabled
      cursor width field
  dsimp only at eq updated segEq r4 r14 r0 r1 r8 r15 r46 r47
  subst pc mem seg
  let heap := storeLE 4 m (r 0 + 28) (word (pos + 1 + k + n))
  have code : Mapped btcdAMD64NextBase btcdAMD64Next heap := mapped_store text (by decide) mapped
  have raSlot : readLE heap (sp - 8) 8 = bp :=
    ((slot.storeField 28 4 (by decide)).read_store _ _).trans saved
  have addrSlot : readLE heap sp 8 = ra :=
    ((ret.storeField 28 4 (by decide)).read_store _ _).trans caller
  have old : readLE heap btcdAMD64Barrier 4 = readLE m btcdAMD64Barrier 4 :=
    (flag.storeField 28 4 (by decide)).read_store _ _
  have stored : readLE heap (v 4 + 72) 8 = ptr := by
    rw [r4]
    exact ((spill.storeField 28 4 (by decide)).read_store _ _).trans reload
  apply WithCalls.prepend (Through.native path)
  refine WithCalls.map (Pair.publish_cursor v f₁ heap true fs ra sp bp ptr
    (r 1) n (cap - (pos + 1 + k)) code image (r0.symm ▸ text)
    (r0.symm ▸ slot) (r0.symm ▸ ret) (r4.trans stack) raSlot addrSlot back link
    (r46.trans low) (r47.trans high) (by rw [r4]; exact fun _ => wordSlot)
    stored (by rw [r4, r14, r0]; exact ready) ?_) ?_
  · intro u f₂ out same regs lo hi
    have onFlag : readLE out btcdAMD64Barrier 4 ≠ 0 := by
      rw [same.read barrier, old]
      exact enabled
    have u4 : u 4 = v 4 := regs 4 (by decide) (by decide)
    have u14 : u 14 = v 14 := regs 14 (by decide) (by decide)
    have u0 : u 0 = r 0 :=
      (show u 0 = v 0 from regs 0 (by decide) (by decide)).trans r0
    have u1 : u 1 = r 1 :=
      (show u 1 = v 1 from regs 1 (by decide) (by decide)).trans r1
    have u8 : u 8 = r 8 :=
      (show u 8 = v 8 from regs 8 (by decide) (by decide)).trans r8
    have u15 : u 15 = r 15 :=
      (show u 15 = v 15 from regs 15 (by decide) (by decide)).trans r15
    have u3 : u 3 = ptr := (show u 3 = readLE heap (v 4 + 72) 8 from
      regs 3 (by decide) (by decide)).trans stored
    obtain ⟨t, steps, hit, header, tls, rsp, thread, tok, dataPtr, l, h⟩ :=
      sizePrefix u f₂ out fs pos k cap n (same.mapped image code)
        (u0.symm ▸ text) (u0.symm ▸ flag) onFlag
        limit (by omega) full (u15.trans field) (u8.trans space)
    rw [u0, u3] at header
    refine ⟨t, steps, hit, ?_, tls, rsp.trans u4, thread.trans u14,
      tok.trans (u0.trans r0.symm), ?_, l.trans lo, h.trans hi⟩
    · rw [r0]
      exact header
    · exact dataPtr.trans u1
  · rintro t ⟨⟨exit, endSP, endBP, thread, tls, l, h, ok, out⟩, within⟩
    rw [r0] at out
    rw [r0, r14] at within
    refine ⟨⟨exit, endSP, endBP, thread.trans r14, tls, l.trans r46, h.trans r47, ok,
      fun off width fits => out.read (obj.field off width fits), out⟩, ?_⟩
    apply (within obj).prepend
    exact fun _ h => ⟨h, (h.2.storeField 28 4 (by decide)).read_store _ _⟩

/-- A complete length-prefixed push installs the exact slice, preserving
protected memory outside the updated fields. -/
theorem enabledPrefix :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase + 839, r, f, m, fs⟩
      (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
        let expected := (publishSlice m (r 0) ptr (r 1) (pos + 1 + k) n cap)
        SameReceiver (r 0) expected t.mem ∧ Keeps guard expected t.mem) := by
  apply WithCalls.map (enabledPrefix_cursor r f m fs ptr pos k cap n ra sp bp mapped text
    slot ret saved caller stack flag enabled spill reload limit short full cursor width field
    space obj image barrier back link low high wordSlot ready)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next
