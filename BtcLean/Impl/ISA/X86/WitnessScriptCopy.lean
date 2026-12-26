import BtcLean.Impl.ISA.Core.StackUnits
import BtcLean.Impl.ISA.Core.RowsInput
import BtcLean.Impl.ISA.X86.FrameRows
import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.WitnessScriptCall
import BtcLean.Impl.ISA.X86.WitnessScriptRowCode

/-!
  # The copy of the witness items on x86-64

  ExecuteWitnessScript copies the items of its caller into a new script
  stack. For each item it writes a header, requests a block and copies the
  bytes. An empty item gets no block, and a single byte is copied without a
  call.

  Checked claims:
  * Each turn of the loop copies the next item.
  * The loop copies all items.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (copied_byte)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs new q src : Word} {C : ExecuteCall}
  {mine extra : List (Word × Nat)} {k left : Nat} {rows done : List StackRow} {m : Memory}
  {dst : Word} {u : State} {post : State → Prop}

/-- The facts that hold during the whole call. -/
abbrev ExecuteFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) (C : ExecuteCall) : Prop :=
  FrameFixed p H lib S base fs executeShape C.sp C.rest

/-- The copy after the items `done`. -/
abbrev ExecuteCopy {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (new dst : Word)
    (rows done : List StackRow) (extra : List (Word × Nat)) : Prop :=
  RowCopy H S base start executeShape C.sp C.rest mine k m (C.copying new dst rows.length) new rows
    done extra

/-- The place of the next item. -/
private theorem step (a : Word) (n : Nat) :
    a + word (24 * n) + 24#64 = a + word (24 * (n + 1)) := by
  rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add, Nat.mul_add_one]

/-- The bytes are there. The header is closed and the loop goes on. -/
private theorem rowClose (fixed : ExecuteFixed p H lib S base fs C) (linked : Linked p base)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512)
    (small : rows[done.length].bytes.length ≤ 4000000)
    (h : ExecuteCopy H S base start C mine k u.mem new (nextHeader new done).1 rows done
      (scriptBlocks q rows[done.length].bytes.length))
    (site : RowSite C fs (src + word (24 * done.length)) (src + word (24 * rows.length))
      (executeEntry + 250) u) (at_ : u.regs 1 = q)
    (size : u.regs 13 = word rows[done.length].bytes.length)
    (null : rows[done.length].bytes.length = 0 ↔ q = 0)
    (header : FreshHeader u.mem (nextHeader new done).1 q rows[done.length].bytes.length)
    (data : ShaReply.argument u.mem q (word rows[done.length].bytes.length) =
      rows[done.length].bytes)
    (next : ∀ v row, v.regs 0 = new + word (24 * (done.length + 1)) →
      RowSite C fs (src + word (24 * (done.length + 1))) (src + word (24 * rows.length))
        (executeEntry + (if done.length + 1 = rows.length then 320 else 278)) v →
      ExecuteCopy H S base start C mine k v.mem new (new + word (24 * (done.length + 1))) rows
        (done ++ [row]) [] → Served p lib post v) : Served p lib post u := by
  have code := linked.work fixed.ses h.state.work
  have write := fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self),
      nextHeader_part more few⟩ (by simp [nextHeader])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r3, r14, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, pc', tls', r0', r3', regs, same⟩ := rowNext (f := f) (fs := fsV) code
    fixed.room frame r3 (h.state.cells (40#64, 8, _) List.mem_cons_self) at_ size r15 write
  have test : (src + word (24 * rows.length) = src + word (24 * done.length) + 24#64) ↔
      done.length + 1 = rows.length := by
    rw [step, BitVec.add_right_inj, ← BitVec.toNat_inj, Counts.value (by omega),
      Counts.value (by omega)]
    omega
  simp only [test] at pc'
  have h1 := h.store fixed copying_clear more few (storeLE_changes (a := (nextHeader new done).1 +
    8#64) (n := 8) (v := q + word rows[done.length].bytes.length))
    (List.forall_mem_singleton.mpr (.inl (.at_ (s := nextHeader new done) 8#64 8
      (by simp [nextHeader]))))
  have gap (some : rows[done.length].bytes.length ≠ 0) :
      Apart (nextHeader new done) (q, rows[done.length].bytes.length) :=
    ((List.pairwise_cons.mp (List.pairwise_append.mp h.state.work.apart).1).1 _
      (List.mem_append_right _ (by rw [blocks_some some]; exact List.mem_singleton_self _))).mono
        (nextHeader_part more few)
  obtain ⟨first, -, last⟩ := header
  have row : StackRow.At ⟨q, rows[done.length].bytes.length, rows[done.length].bytes⟩
      (storeLE 8 m ((nextHeader new done).1 + 8#64) (q + word rows[done.length].bytes.length))
      (nextHeader new done).1 := by
    refine ⟨?_, StackReads.eight .., ?_, le_rfl, small, null, ?_⟩
    all_goals dsimp only
    · exact (StackReads.topSkips (sp := (nextHeader new done).1) 8#64 (by decide)).trans first
    · exact (StackReads.skip (sp := (nextHeader new done).1) 8#64 16#64 (by decide)).trans last
    · refine (slice_congr (by omega) fun i lt => ?_).trans data
      refine storeLE_changes _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit => ?_))
      exact gap (by omega) _ (Part.at_ (s := nextHeader new done) 8#64 8 (by simp [nextHeader]) _
        hit) (hits_offset lt)
  have h2 := (h1.snoc (row := ⟨q, _, rows[done.length].bytes⟩) more row rfl).frame fixed few
    (os := [(40#64, 8)]) (by simpa [spots] using storeLE_changes) (by decide)
    (copying_next (dst' := (nextHeader new done).1 + 24#64) h1.state.cells)
  have at_dst : (nextHeader new done).1 + 24#64 = new + word (24 * (done.length + 1)) := step ..
  rw [at_dst] at h2
  rw [at_dst] at r0' same
  rw [step] at r3'
  exact .code path (next v _ r0' ⟨pc', tls', path.direction.trans df,
    (regs 4 (by decide) (by decide) (by decide)).trans top,
    (regs 5 (by decide) (by decide) (by decide)).trans frame, r3',
    (regs 14 (by decide) (by decide) (by decide)).trans r14,
    (regs 15 (by decide) (by decide) (by decide)).trans r15⟩ (same.symm ▸ h2))

/-- The next header can be written. -/
private theorem headerWrite (fixed : ExecuteFixed p H lib S base fs C)
    (h : ExecuteCopy H S base start C mine k m new dst rows done extra)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512) :
    UserSpan p.writable (nextHeader new done).1 24 :=
  fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self),
      nextHeader_part more few⟩ (by simp [nextHeader])

/-- One turn of the loop copies the next item. -/
theorem copyRow (fixed : ExecuteFixed p H lib S base fs C) (linked : Linked p base)
    (input : RowsInput H p.readable S base src rows) (more : done.length < rows.length)
    (h : ExecuteCopy H S base start C mine (k + units rows[done.length].bytes.length) u.mem new
      (nextHeader new done).1 rows done [])
    (site : RowSite C fs (src + word (24 * done.length)) (src + word (24 * rows.length))
      (executeEntry + 278) u)
    (next : ∀ v row, v.regs 0 = new + word (24 * (done.length + 1)) →
      RowSite C fs (src + word (24 * (done.length + 1))) (src + word (24 * rows.length))
        (executeEntry + (if done.length + 1 = rows.length then 320 else 278)) v →
      ExecuteCopy H S base start C mine k v.mem new (new + word (24 * (done.length + 1))) rows
        (done ++ [row]) [] → Served p lib post v) : Served p lib post u := by
  have few : rows.length ≤ 8000512 := input.few.trans (by decide)
  have source := input.now h.state.work more
  have small := source.small
  have write := headerWrite fixed h more few
  have code := linked.work fixed.ses h.state.work
  have item : Part (src + word (24 * done.length), 24) (src, 24 * rows.length) := by
    refine Part.at_ (s := (src, 24 * rows.length)) _ 24 ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  have apart : Apart (nextHeader new done) (src + word (24 * done.length), 24) :=
    ((h.state.work.foreign (r := (src, 24 * rows.length)) input.owned
      (List.mem_append_left _ List.mem_cons_self)).mono (nextHeader_part more few)).mono_right item
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r3, r14, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest⟩ := rowHead (f := f) (fs := fsV) code fixed.room top frame r3
    (h.state.cells (40#64, 8, _) List.mem_cons_self) source.read write apart source.first
    source.last small
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases none : rows[done.length].bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, r1, r13, regs, keep, header⟩ := rest
    have h1 := h.store fixed copying_clear more few keep (List.forall_mem_singleton.mpr
      (.inl .refl))
    refine rowClose (q := 0) fixed linked more few small (by
      rw [none]
      exact ⟨h1.state.fewer, h1.copied, h1.same⟩)
      ⟨pcT, tlsT, dfT,
        (regs 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans top,
        (regs 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans frame,
        (regs 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r3,
        (regs 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r14,
        (regs 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r15⟩ r1
      (r13.trans (by rw [none]; rfl)) (by simp [none]) (none.symm ▸ header) ?_ next
    rw [List.length_eq_zero_iff.mp none]
    simp [ShaReply.argument, word]
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨heap, call, keep, count⟩ := rest
    have h1 := h.store fixed copying_clear more few keep (List.forall_mem_singleton.mpr
      (.inl .refl))
    refine h1.createLarge fixed copying_clear few call dfT (by decide) count
      (Nat.pos_of_ne_zero none) (small.trans (by decide)) fun v site some h2 => ?_
    have source := input.now h2.state.work more
    have write := headerWrite fixed h2 more few
    have code := linked.work fixed.ses h2.state.work
    have own := fixed.ses.writable h2.state.work (r := (v.regs 0, rows[done.length].bytes.length))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_singleton_self _)))), .refl⟩ (by dsimp only; omega)
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := site
    dsimp only at *
    subst pcE tlsV
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := keptV
    obtain ⟨-, w, path, heap', keep', header, rest⟩ := rowGranted (f := fV) (fs := fsW) code
      fixed.room topV (k5.trans frame) (k3.trans r3) k12 rfl
      (h2.state.cells (40#64, 8, _) List.mem_cons_self) source.read write source.first
      source.last small source.source own none
    have h3 := h2.store fixed copying_clear more few keep' (List.forall_mem_singleton.mpr
      (.inl .refl))
    have dfW := path.direction.trans dfV
    have null : rows[done.length].bytes.length = 0 ↔ rV 0 = 0 :=
      ⟨fun eq => absurd eq none, fun eq => absurd eq some⟩
    have data := (input.now h3.state.work more).data
    refine .code path ?_
    by_cases one : rows[done.length].bytes.length = 1
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨pcW, tlsW, r1, r13, regs, same⟩ := rest
      have keepW : Changes [(rV 0, 1)] heap' w.mem := same ▸ storeLE_changes
      have inside : ∀ r ∈ [(rV 0, 1)], ∃ b ∈ [(rV 0, rows[done.length].bytes.length)],
          Part r b := List.forall_mem_singleton.mpr
        ⟨_, List.mem_singleton_self _, .head (by omega)⟩
      have h4 := h3.store fixed copying_clear more few keepW fun r mem => .inr (inside r mem)
      have headerW := h3.header (rs := [(rV 0, 1)]) (os := []) fixed more few
        (h3.state.own fixed (by simpa [spots] using keepW) (copyBlocks_parts more few
          fun r mem => .inr (inside r mem)) (by simp [FrameShape.Fits])) inside
        (by simp [FrameShape.Fits]) header
      have at_ (j : Nat) (out : j ∉ [0, 1, 6, 12, 13]) (lt : j < 16) := regs j out lt
      exact rowClose fixed linked more few small (by rw [blocks_some none]; exact h4)
        ⟨pcW, tlsW, dfW, (at_ 4 (by decide) (by decide)).trans topV,
          (at_ 5 (by decide) (by decide)).trans (k5.trans frame),
          (at_ 3 (by decide) (by decide)).trans (k3.trans r3),
          (at_ 14 (by decide) (by decide)).trans (k14.trans r14),
          (at_ 15 (by decide) (by decide)).trans (k15.trans r15)⟩ r1
        (r13.trans (by rw [one])) null headerW (by rw [same]; exact copied_byte one data) next
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨call, r7, r6, r2⟩ := rest
      have away := input.rowAway _ (List.getElem_mem more)
      refine h3.move fixed copying_clear more few call dfW (by decide) (by omega) r7 r6 r2
        (List.mem_singleton_self _) source.source away header fun x site at_ same header h4 => ?_
      have dataX := same.trans (input.now (h3.call fixed copying_clear few call).state.work
        more).data
      have code := linked.work fixed.ses h4.state.work
      obtain ⟨pcX, rX, fX, mX, fsX⟩ := x
      obtain ⟨pcE, topX, keptX, tlsX, dfX⟩ := site
      dsimp only at *
      subst pcE tlsX
      rw [calleeSaved_all] at keptX
      simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptX
      obtain ⟨l3, l5, -, l13, l14, l15⟩ := keptX
      obtain ⟨-, y, path', pcY, tlsY, r1, regs, sameY⟩ := rowMoved (r := rX) (f := fX)
        (fs := fsX) code
      exact .code path' (rowClose fixed linked more few small
        (by rw [blocks_some none, sameY]; exact h4)
        ⟨pcY, tlsY, path'.direction.trans dfX, (regs 4 (by decide)).trans topX,
          (regs 5 (by decide)).trans (l5.trans (k5.trans frame)),
          (regs 3 (by decide)).trans (l3.trans (k3.trans r3)),
          (regs 14 (by decide)).trans (l14.trans (k14.trans r14)),
          (regs 15 (by decide)).trans (l15.trans (k15.trans r15))⟩ (r1.trans at_)
        ((regs 13 (by decide)).trans l13) null (sameY.symm ▸ header) (sameY.symm ▸ dataX) next)

/-- The loop copies all remaining items. -/
theorem copyRows (fixed : ExecuteFixed p H lib S base fs C) (linked : Linked p base)
    (input : RowsInput H p.readable S base src rows) (count : done.length + left = rows.length)
    (more : 0 < left)
    (h : ExecuteCopy H S base start C mine (k + rowUnits (rows.drop done.length)) u.mem new
      (nextHeader new done).1 rows done [])
    (site : RowSite C fs (src + word (24 * done.length)) (src + word (24 * rows.length))
      (executeEntry + 278) u)
    (next : ∀ v copies, v.regs 0 = new + word (24 * rows.length) →
      RowSite C fs (src + word (24 * rows.length)) (src + word (24 * rows.length))
        (executeEntry + 320) v → copies.length = rows.length →
      ExecuteCopy H S base start C mine k v.mem new (new + word (24 * rows.length)) rows copies
        [] → Served p lib post v) : Served p lib post u := by
  induction left generalizing done u with
  | zero => omega
  | succ left hyp =>
    rw [rowUnits_drop (by omega), ← Nat.add_assoc] at h
    refine copyRow fixed linked input (by omega) h site fun v row r0 site h1 => ?_
    by_cases last : done.length + 1 = rows.length
    · obtain rfl : left = 0 := by omega
      simp only [last, ↓reduceIte] at r0 site h1
      exact next v (done ++ [row]) r0 site (by simp [last])
        ⟨h1.state.fewer, h1.copied, h1.same⟩
    · simp only [last, ↓reduceIte] at site
      have more : (done ++ [row]).length = done.length + 1 := by simp
      exact hyp (done := done ++ [row]) (by omega) (by omega) (by rw [nextHeader, more]; exact h1)
        (by rw [more]; exact site)

end BtcLean.Impl.ISA.X86.Witness
