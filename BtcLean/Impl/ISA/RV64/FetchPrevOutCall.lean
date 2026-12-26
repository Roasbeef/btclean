import BtcLean.Impl.ISA.RV64.FetchPrevOutAsk
import BtcLean.Impl.ISA.RV64.FetchPrevOutCopy
import BtcLean.Impl.ISA.RV64.JoinWindow

/-!
  # The RV64 output lookup up to the call of the fetcher

  With the table in place, fetchInputPrevOut copies the outpoint of the input
  and calls the method of the fetcher.

  Checked claims:
  * The method gets the fetcher and all 36 bytes of the outpoint.
  * The function writes only to its frame.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp : Word}

/-- The frame during the call of the fetcher. The table is at `q`, and the
record of the input is at `row`. -/
structure Asked (m : Memory) (sp q idx row : Word) (heap : Memory) : Prop where
  /-- Nothing else changed. -/
  frame : Framed m heap sp 168
  /-- The return link and the number of inputs. -/
  saved : readLE heap sp 8 = readLE m sp 8 ∧ readLE heap (sp + 96) 8 = readLE m (sp + 96) 8
  /-- The return link of the caller. -/
  outer : readLE heap (sp + 128) 8 = readLE m (sp + 128) 8
  /-- The table. -/
  table : readLE heap (sp + 120) 8 = q
  /-- The offset of the entry. -/
  offset : readLE heap (sp + 112) 8 = idx <<< 3
  /-- The outpoint. -/
  point : ∀ j < 36, heap (sp + 8 + word j) = m (row + word j)

private theorem andThen {s : State} {mid post : State → Prop} (first : CheckedArrives p s mid)
    (rest : ∀ t, mid t → CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨t, path, at_⟩ := first
  obtain ⟨u, tail, done⟩ := rest t at_
  exact ⟨u, path.trans tail, done⟩

private theorem slots {a k b l : Nat} (h : a + k ≤ b ∨ b + l ≤ a)
    (small : a + k ≤ 168 ∧ b + l ≤ 168) :
    DisjointRead (sp + word a) k (sp + word b) l := by
  intro i hi
  have eq : sp + word b + BitVec.ofNat 64 i - (sp + word a) =
      word b + BitVec.ofNat 64 i - word a := by bv_omega
  rw [eq, BitVec.toNat_sub, BitVec.toNat_add, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- With the table in place the function calls the fetcher. -/
theorem calls {q tx idx n rows row itab obj method : Word}
    (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (safe : DisjointRead sp 168 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (read : Span p.readable sp 168) (write : Span p.writable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (made : r 10 = q)
    (spills : readLE m (sp + 136) 8 = tx ∧ readLE m (sp + 144) 8 = idx ∧
      readLE m (sp + 152) 8 = itab ∧ readLE m (sp + 160) 8 = obj)
    (count : DataAccess p.readable (tx + 16) 8 ∧ readLE m (tx + 16) 8 = n)
    (inside : idx.ult n = true)
    (table : DataAccess p.readable (tx + 8) 8 ∧ DisjointRead sp 168 (tx + 8) 8 ∧
      readLE m (tx + 8) 8 = rows)
    (entry : DataAccess p.readable (rows + idx <<< 3) 8 ∧
      DisjointRead sp 168 (rows + idx <<< 3) 8 ∧ readLE m (rows + idx <<< 3) 8 = row)
    (point : Span p.readable row 36 ∧ row.toNat % 4 = 0 ∧ DisjointRead sp 168 row 36)
    (slot : DataAccess p.readable (itab + 24) 8 ∧ DisjointRead sp 168 (itab + 24) 8 ∧
      readLE m (itab + 24) 8 = method) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase + 86, r, m⟩ (fun t =>
      t.pc = method &&& ~~~1 ∧ t.regs 1 = btcdRV64FetchInputPrevOutBase + 286 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = obj ∧ Asked m sp q idx row t.mem) := by
  have start : Framed m m sp 168 := fun _ _ _ => rfl
  have get {off : Word} (fits : off.toNat + 8 ≤ 168) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (sp + off) 8 := Spend.rvSlot read aligned fits (by decide) even
  rv_block mapped
  simp only [stack, spills.1, spills.2.1, count.2]
  refine ⟨get (by decide) (by decide), count.1, get (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa [BitVec.ult] using inside)]
  rv_block mapped
  simp only [stack, made, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have one := start.write (off := 120) (v := q) (width := 8) (by decide)
  have code := one.mapped safe mapped
  rv_block code
  rw [one _ _ table.2.1, table.2.2]
  refine ⟨table.1, ?_⟩
  simp only [stack, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.write (off := 112) (v := idx <<< 3) (width := 8) (by decide)
  have code := two.mapped safe mapped
  rv_until code ex 122
  rw [two _ _ entry.2.1, entry.2.2]
  refine ⟨entry.1, ?_⟩
  simp only [stack]
  have part {P : Word → Prop} {off : Nat} (span : Span P sp 168) (fits : off + 36 ≤ 168) :
      Span P (sp + word off) 36 := span.field off 36 fits
  have gap : DisjointRead sp 168 row 36 := point.2.2
  have left {b : Word} {k off : Nat} (gap : DisjointRead sp 168 b k) (fits : off + 36 ≤ 168) :
      DisjointRead (sp + word off) 36 b k := (gap.flip.field off 36 fits).flip
  have even {off : Nat} (four : off % 4 = 0) : (sp + word off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine andThen (copyIn code ex (left (off := 60) safe (by decide)) point.1
    (part (off := 60) write (by decide)) ⟨point.2.1, even (off := 60) (by decide)⟩
    (left (off := 60) gap (by decide))) fun u ⟨pc, r2, r27, r6, copy⟩ => ?_
  obtain ⟨pc', regs, mem⟩ := u
  dsimp only at pc r2 r27 r6 copy
  subst pc
  have three : Framed m mem sp 168 := fun a k away =>
    (copy.1 a k (left (off := 60) away (by decide))).trans (two a k away)
  have old {off k : Nat} (h : 96 ≤ off ∨ off + k ≤ 60) (small : off + k ≤ 168) :
      readLE mem (sp + word off) k = readLE (storeLE 8 (storeLE 8 m (sp + 120) q) (sp + 112)
        (idx <<< 3)) (sp + word off) k :=
    copy.1 _ _ (slots (a := 60) (by omega) ⟨by decide, small⟩)
  have code := three.mapped safe mapped
  have here : regs 2 = sp := r2.trans stack
  have table' : readLE mem (sp + 152) 8 = itab :=
      (old (off := 152) (by decide) (by decide)).trans (by
    refine Eq.trans ?_ spills.2.2.1
    change readLE _ (sp + 152) 8 = _
    simp (disch := decide) only [DisjointRead.read_field])
  rv_block code
  simp only [here, table', store64]
  rw [three _ _ slot.2.1, slot.2.2]
  refine ⟨get (by decide) (by decide), slot.1, ?_⟩
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have four := three.write (off := 104) (v := method) (width := 8) (by decide)
  have code := four.mapped safe mapped
  have r6' : regs 6 = sp + 60 := r6
  rv_until code ex 206
  simp only [here]
  have cross : DisjointRead (sp + word 8) 36 (sp + word 60) 36 :=
    slots (by decide) (by decide)
  refine andThen (copyOut code ex (left (off := 8) safe (by decide))
    (by change Span _ (regs 6) _; rw [r6']; exact part (off := 60) read (by decide))
    (part (off := 8) write (by decide))
    ⟨by change (regs 6).toNat % 4 = 0; rw [r6']; exact even (off := 60) (by decide),
      even (off := 8) (by decide)⟩
    (by change DisjointRead _ _ (regs 6) _; rw [r6']; exact cross))
    fun v ⟨pc, r2v, r27v, again⟩ => ?_
  obtain ⟨pc', last, out⟩ := v
  dsimp only at pc r2v r27v again
  subst pc
  have done : Framed m out sp 168 := fun a k away =>
    (again.1 a k (left (off := 8) away (by decide))).trans (four a k away)
  have code := done.mapped safe mapped
  have here' : last 2 = sp := r2v.trans here
  have late {off k : Nat} (h : 96 ≤ off ∨ off + k ≤ 8) (small : off + k ≤ 168) :
      readLE out (sp + word off) k = readLE (storeLE 8 mem (sp + 104) method) (sp + word off) k :=
    again.1 _ _ (slots (a := 8) (by omega) ⟨by decide, small⟩)
  have keep {off : Nat} (h : off = 0 ∨ off = 96 ∨ off = 112 ∨ off = 120 ∨ off = 128 ∨ off = 160) :
      readLE out (sp + word off) 8 = readLE (storeLE 8 (storeLE 8 m (sp + 120) q) (sp + 112)
        (idx <<< 3)) (sp + word off) 8 := by
    refine (late (by omega) (by omega)).trans (Eq.trans ?_ (old (by omega) (by omega)))
    exact (show DisjointRead _ _ _ _ from slots (a := 104) (k := 8) (b := off) (l := 8) (by omega)
      ⟨by decide, by omega⟩).read_store _ _
  have objR : readLE out (sp + 160) 8 = obj := (keep (off := 160) (by decide)).trans (by
    refine Eq.trans ?_ spills.2.2.2
    change readLE _ (sp + 160) 8 = _
    simp (disch := decide) only [DisjointRead.read_field])
  have methodR : readLE out (sp + 104) 8 = method :=
    (late (off := 104) (by decide) (by decide)).trans
    (Scan.read_eight ..)
  rv_block code
  simp only [here', objR, methodR]
  refine ⟨get (by decide) (by decide), get (by decide) (by decide), ?_⟩
  have plain {off : Nat} (h : off = 0 ∨ off = 96 ∨ off = 128) :
      readLE (storeLE 8 (storeLE 8 m (sp + 120) q) (sp + 112) (idx <<< 3)) (sp + word off) 8 =
        readLE m (sp + word off) 8 :=
    ((show DisjointRead _ _ _ _ from slots (a := 112) (k := 8) (b := off) (l := 8) (by omega)
      ⟨by decide, by omega⟩).read_store _ _).trans
      ((show DisjointRead _ _ _ _ from slots (a := 120) (k := 8) (b := off) (l := 8) (by omega)
        ⟨by decide, by omega⟩).read_store _ _)
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  refine ⟨_, .refl, rfl, rfl, here', r27v.trans r27, rfl, done, ⟨?_, ?_⟩, ?_, ?_, ?_,
    fun j lt => ?_⟩
  · have same := (keep (off := 0) (by decide)).trans (plain (by decide))
    rwa [zero] at same
  · exact (keep (off := 96) (by decide)).trans (plain (by decide))
  · exact (keep (off := 128) (by decide)).trans (plain (by decide))
  · refine (keep (off := 120) (by decide)).trans ?_
    change readLE _ (sp + 120) 8 = _
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · exact (keep (off := 112) (by decide)).trans (Scan.read_eight ..)
  · refine (again.2 j lt).trans ?_
    change storeLE 8 mem (sp + 104) method (regs 6 + word j) = _
    rw [r6']
    have beside : Framed mem (storeLE 8 mem (sp + 104) method) (sp + 104) 8 :=
      fun _ _ away => away.read_store _ _
    refine (beside.byte (slots (a := 104) (b := 60) (l := 36) (by decide) (by decide)) lt).trans ?_
    exact (copy.2 j lt).trans (two.byte gap lt)

end BtcLean.Impl.ISA.RV64.FetchPrevOut
