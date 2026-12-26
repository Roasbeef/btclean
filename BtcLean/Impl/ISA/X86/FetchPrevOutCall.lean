import BtcLean.Impl.ISA.X86.FetchPrevOutAsk
import BtcLean.Impl.ISA.X86.FetchPrevOutCopy

/-!
  # The x86-64 output lookup up to the call of the fetcher

  With the table in place, fetchInputPrevOut copies the outpoint of the input
  and calls the method of the fetcher.

  Checked claims:
  * The method gets the fetcher and all 36 bytes of the outpoint.
  * The function writes only to its frame.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {sp fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The frame during the call of the fetcher. The table is at `q`, and the
record of the input is at `row`. -/
structure Asked (m : Memory) (sp q row : Word) (heap : Memory) : Prop where
  /-- Nothing else changed. -/
  frame : Framed m heap sp 160
  /-- The return link. -/
  link : readLE heap sp 8 = btcdAMD64FetchInputPrevOutBase + 250
  /-- The number of inputs, the base pointer and the return link of the caller,
  and the index of the input. -/
  saved : ∀ off ∈ [96, 112, 120, 136], readLE heap (sp + word off) 8 = readLE m (sp + word off) 8
  /-- The table. -/
  table : readLE heap (sp + 104) 8 = q
  /-- The outpoint. -/
  point : ∀ j < 36, heap (sp + 8 + word j) = m (row + word j)

private theorem andThen {s : State} {mid post : State → Prop} (first : CheckedArrives p s mid)
    (rest : ∀ t, mid t → CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨low, t, path, at_⟩ := first
  obtain ⟨-, u, tail, done⟩ := rest t at_
  exact ⟨low, u, path.trans tail, done⟩

private theorem slots {a k b l : Nat} (h : a + k ≤ b ∨ b + l ≤ a)
    (small : a + k ≤ 160 ∧ b + l ≤ 160) :
    DisjointRead (sp + word a) k (sp + word b) l := by
  intro i hi
  have eq : sp + word b + BitVec.ofNat 64 i - (sp + word a) =
      word b + BitVec.ofNat 64 i - word a := by bv_omega
  rw [eq, BitVec.toNat_sub, BitVec.toNat_add, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- With the table in place the function calls the fetcher. -/
theorem calls {q tx idx n rows row itab obj method : Word}
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (safe : DisjointRead sp 160 btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (read : UserSpan p.readable sp 160) (write : UserSpan p.writable sp 160)
    (stack : r 4 = sp + 8) (made : r 0 = q)
    (spills : readLE m (sp + 128) 8 = tx ∧ readLE m (sp + 136) 8 = idx ∧
      readLE m (sp + 144) 8 = itab ∧ readLE m (sp + 152) 8 = obj)
    (count : UserSpan p.readable (tx + 16) 8 ∧ readLE m (tx + 16) 8 = n)
    (inside : idx.ult n = true)
    (table : UserSpan p.readable (tx + 8) 8 ∧ DisjointRead sp 160 (tx + 8) 8 ∧
      readLE m (tx + 8) 8 = rows)
    (entry : UserSpan p.readable (rows + idx <<< 3) 8 ∧
      DisjointRead sp 160 (rows + idx <<< 3) 8 ∧ readLE m (rows + idx <<< 3) 8 = row)
    (point : UserSpan p.readable row 36 ∧ DisjointRead sp 160 row 36)
    (slot : UserSpan p.readable (itab + 24) 8 ∧ DisjointRead sp 160 (itab + 24) 8 ∧
      readLE m (itab + 24) 8 = method) (canonical : method.toNat < 2 ^ 47) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase + 125, r, f, m, fs⟩ (fun t =>
      t.pc = method ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = obj ∧ Asked m sp q row t.mem) := by
  have start : Framed m m sp 160 := fun _ _ _ => rfl
  obtain ⟨atTx, atIdx, atItab, atObj⟩ := spills
  simp only [BitVec.ofNat_eq_ofNat] at atTx atIdx count
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.ofNat_eq_ofNat, atTx, atIdx, count.2]
  refine ⟨Spend.xSlot read (by decide), count.1, Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simpa [BitVec.ult] using inside)]
  x86_block mapped
  simp only [zeroAdd, stack, made, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have one := start.write (off := 104) (v := q) (width := 8) (by decide)
  have code := one.mapped safe mapped
  have rows' := (one _ _ table.2.1).trans table.2.2
  have entry' := (one _ _ entry.2.1).trans entry.2.2
  simp only [BitVec.ofNat_eq_ofNat] at rows' entry'
  x86_block code 164
  simp only [zeroAdd]
  simp only [BitVec.ofNat_eq_ofNat, rows', BitVec.add_zero, entry']
  refine ⟨table.1, entry.1, ?_⟩
  have part {P : Word → Prop} {off : Nat} (span : UserSpan P sp 160) (fits : off + 36 ≤ 160) :
      UserSpan P (sp + word off) 36 := span.field off 36 fits
  have left {b : Word} {k off : Nat} (gap : DisjointRead sp 160 b k) (fits : off + 36 ≤ 160) :
      DisjointRead (sp + word off) 36 b k := (gap.flip.field off 36 fits).flip
  refine andThen (copyIn code ex (left (off := 60) safe (by decide)) stack rfl point.1
    (part (off := 60) write (by decide)) (left (off := 60) point.2 (by decide)))
    fun u ⟨pc, r2, seg, r4, r5, g, lo, hi, copy⟩ => ?_
  obtain ⟨pc', regs, fl, mem, _⟩ := u
  dsimp only at pc r2 seg r4 r5 g lo hi copy
  subst pc seg
  have two : Framed m mem sp 160 := fun a k away =>
    (copy.changes.read (.single (left (off := 60) away (by decide)))).trans (one a k away)
  have code := two.mapped safe mapped
  have old {off k : Nat} (h : 96 ≤ off ∨ off + k ≤ 60) (small : off + k ≤ 160) :
      readLE mem (sp + word off) k = readLE (storeLE 8 m (sp + 104) q) (sp + word off) k :=
    copy.changes.read (.single (slots (a := 60) (by omega) ⟨by decide, small⟩))
  x86_block code 209
  simp only [zeroAdd, r4, BitVec.add_assoc, BitVec.reduceAdd]
  have itab' : readLE mem (sp + 144#64) 8 = itab := by
    refine (old (off := 144) (by decide) (by decide)).trans (Eq.trans ?_ atItab)
    exact (slots (a := 104) (k := 8) (b := 144) (l := 8) (by decide) (by decide)).read_store _ _
  have method' : readLE mem (itab + 24#64) 8 = method := (two _ _ slot.2.1).trans slot.2.2
  simp only [BitVec.ofNat_eq_ofNat, itab', method']
  refine ⟨Spend.xSlot read (by decide), slot.1, ?_⟩
  have cross : DisjointRead (sp + word 8) 36 (sp + word 60) 36 := slots (by decide) (by decide)
  refine andThen (copyOut code ex (left (off := 8) safe (by decide)) r4 r2
    (part (off := 60) read (by decide)) (part (off := 8) write (by decide)) cross)
    fun v ⟨pc, seg, r1', r4', r5', g', lo', hi', again⟩ => ?_
  obtain ⟨pc', last, fl', out, _⟩ := v
  dsimp only at pc seg r1' r4' r5' g' lo' hi' again
  subst pc seg
  have three : Framed m out sp 160 := fun a k away =>
    (again.changes.read (.single (left (off := 8) away (by decide)))).trans (two a k away)
  have code := three.mapped safe mapped
  have late {off k : Nat} (h : 96 ≤ off) (small : off + k ≤ 160) :
      readLE out (sp + word off) k = readLE (storeLE 8 m (sp + 104) q) (sp + word off) k :=
    (again.changes.read (.single (slots (a := 8) (by omega) ⟨by decide, small⟩))).trans
      (old (.inl h) small)
  have plain {off : Nat} (h : off = 96 ∨ 112 ≤ off) (small : off + 8 ≤ 160) :
      readLE out (sp + word off) 8 = readLE m (sp + word off) 8 :=
    (late (by omega) small).trans
      ((slots (a := 104) (k := 8) (b := off) (l := 8) (by omega) ⟨by decide, small⟩).read_store _ _)
  have obj' : readLE out (sp + 152#64) 8 = obj :=
    (plain (off := 152) (by decide) (by decide)).trans atObj
  x86_block code
  simp only [zeroAdd, r4', BitVec.add_assoc, BitVec.reduceAdd, BitVec.sub_eq_add_neg,
    BitVec.reduceNeg]
  simp only [obj']
  have four := three.write (off := 0) (v := btcdAMD64FetchInputPrevOutBase + 250) (width := 8)
    (by decide)
  have zero : sp + 0#64 = sp := BitVec.add_zero _
  have dest : last 1 = method := r1'.trans rfl
  have above (off k : Nat) (low : 8 ≤ off) (small : off + k ≤ 160) (v : Word) :
      readLE (storeLE 8 out (sp + 0#64) v) (sp + word off) k = readLE out (sp + word off) k :=
    (slots (a := 0) (k := 8) (b := off) (l := k) (by omega) ⟨by decide, small⟩).read_store _ _
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), by
    dsimp only; rwa [dest], _, .refl, dest, zero, r5'.trans r5, g'.trans g, rfl, lo'.trans lo,
    hi'.trans hi, rfl, four, ?_, fun off mem => ?_, ?_, fun j lt => ?_⟩
  · dsimp only
    rw [zero]
    exact Scan.read_eight ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact (above off 8 (by omega) (by omega) _).trans (plain (by omega) (by omega))
  · exact (above 104 8 (by decide) (by decide) _).trans
      ((late (off := 104) (by decide) (by decide)).trans (Scan.read_eight ..))
  have beside : Framed out (storeLE 8 out (sp + 0#64) (btcdAMD64FetchInputPrevOutBase + 250#64))
      (sp + 0#64) 8 := fun _ _ away => away.read_store _ _
  refine (beside.byte (slots (a := 0) (b := 8) (l := 36) (by decide) (by decide)) lt).trans ?_
  refine (again.bytes j lt trivial).trans ((copy.bytes j lt trivial).trans ?_)
  exact one.byte point.2 lt

end BtcLean.Impl.ISA.X86.FetchPrevOut
