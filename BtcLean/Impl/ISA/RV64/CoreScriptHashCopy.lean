import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalDupCopy
import BtcLean.Impl.ISA.RV64.CoreScriptHashCopyCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashCopyState

/-!
  # One element of the stack copy on RV64

  For each element VerifyScript requests a block, writes a header and copies
  the bytes. An empty element gets no block, and a single byte is copied
  without a call.

  Checked claims:
  * Each turn of the loop copies the next element of the stack.
  * The loop copies the whole stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval (Linked copied_byte)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out new q src dst pc : Word} {R : VerifyCall}
  {mine extra rs os : List (Word × Nat)} {k l cap left : Nat} {rows done : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {bytes : List UInt8}

/-- VerifyScript is in the loop at `pc`, and `done` elements are finished. -/
def CopySite (R : VerifyCall) (out new : Word) (rows done : Nat) (pc : Word) (v : State) : Prop :=
  VerifySite (R.copying (out + word (24 * done)) (new + word (24 * done))
    (out + word (24 * rows))) pc v

/-- Stores to the next header and to new blocks keep the state. -/
private theorem CopyState.store
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (more : done.length < rows.length) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b) :
    CopyState H S base start R mine k heap vals out cap rows new done extra := by
  have inside : ∀ r ∈ rs, ∃ b ∈ copyBlocks out cap rows new done extra, Part r b := by
    intro r mem
    rcases own r mem with part | ⟨b, mem, part⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, part.trans (h.header more)⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem)),
        part⟩
  have keep' : Changes (rs ++ spots R.sp []) m heap := by simpa [spots] using keep
  refine h.changes fixed more keep' own (by simp) (by simp)
    (h.state.kept (rs := rs) (os := []) fixed (.changes keep' ?_) inside (by simp)
      fun o mem => (above o mem).2)
  intro r mem
  obtain ⟨b, mem, part⟩ := inside r (by simpa [spots] using mem)
  exact h.state.work.owned ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩

/-- The next header does not change when the new block is filled. -/
private theorem CopyState.headerRead
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (more : done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ extra, Part r b)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) (o : Word) (le : o.toNat + 8 ≤ 24) :
    readLE heap ((nextHeader new done).1 + o) 8 = readLE m ((nextHeader new done).1 + o) 8 := by
  have part : Part ((nextHeader new done).1 + o, 8) (new, 24 * rows.length) :=
    (Part.at_ (s := nextHeader new done) o 8 le).trans (h.header more)
  have outer : (new, 24 * rows.length) ∈ copyBlocks out cap rows new done extra :=
    List.mem_append_right _ List.mem_cons_self
  refine keep.read (h.state.work.owned (r := (_, 8))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ outer), part⟩)
    (Clear.apart (r := (_, 8)) fun r mem => ?_)
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨b, mem, inner⟩ := own r mem
    have pairs := List.pairwise_append.mp (List.pairwise_append.mp h.state.work.apart).1
    exact (((List.pairwise_cons.mp pairs.2.1).1 b (List.mem_append_right _ mem)).symm.mono
      inner).mono_right part
  · exact (h.state.away ((R.slots fit r mem).trans fixed.frame.inside) _ outer).mono_right part

/-- The header at `dst` describes a full block of `l` bytes at `q` that has
no contents yet. -/
def FreshHeader (m : Memory) (dst q : Word) (l : Nat) : Prop :=
  readLE m dst 8 = q ∧ readLE m (dst + 8#64) 8 = q ∧ readLE m (dst + 16#64) 8 = q + word l

/-- The new header survives changes to the new block. -/
private theorem CopyState.fresh
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (more : done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ extra, Part r b)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
    (header : FreshHeader m (nextHeader new done).1 q l) :
    FreshHeader heap (nextHeader new done).1 q l := by
  have at_ := h.headerRead fixed more keep own fit
  have zero := at_ 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  exact ⟨zero.trans header.1, (at_ 8#64 (by decide)).trans header.2.1,
    (at_ 16#64 (by decide)).trans header.2.2⟩

/-- The next element has a block and a header. -/
private theorem copyHeader (fixed : VerifyFixed p H lib S base start R)
    (h : CopyState H S base start R mine (k + 1) u.mem vals out cap rows new done [])
    (above : Above vals) (more : done.length < rows.length)
    (site : CopySite R out new rows.length done.length (verifyEntry + 834) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v q, CopySite R out new rows.length done.length (verifyEntry + 788) v →
      v.regs 15 = q → (rows[done.length].bytes.length = 0 ↔ q = 0) →
      FreshHeader v.mem (nextHeader new done).1 q rows[done.length].bytes.length →
      CopyState H S base start R mine k v.mem vals out cap rows new done
        (scriptBlocks q rows[done.length].bytes.length) → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have source := h.stack.rows done.length more
  have small := short _ (List.getElem_mem more)
  obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le more h.stack.fits)
  have read := fixed.ses.readable h.state.work (r := (out + word (24 * done.length), 24))
    ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem))), part⟩
  have write := fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), h.header more⟩
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 834 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, holdT, size, keep, rest⟩ := copyHead linked hold read
    (header_even h.even _) write (header_even h.newEven _) source.first source.last small
  have h1 := h.store fixed above more keep (List.forall_mem_singleton.mpr (.inl .refl))
  by_cases none : rows[done.length].bytes.length = 0
  · simp only [none, ↓reduceIte] at rest size
    obtain ⟨pcT, r15⟩ := rest
    obtain ⟨pcV, rV, mV⟩ := t
    dsimp only at *
    subst pcT
    obtain ⟨v, path', pcV, regs, at_, keep', first, last, stop⟩ := copyFill (l := 0)
      (fixed.linked.work fixed.ses h1.state.work) holdT r15 size write (header_even h.newEven _)
    refine .code (path.trans path') (next v 0 ⟨pcV, regs⟩ at_ (by simp [none])
      (none.symm ▸ ⟨first, last, stop⟩) ?_)
    have h2 := h1.store fixed above more keep' (List.forall_mem_singleton.mpr (.inl .refl))
    rw [none]
    exact { h2 with state := h2.state.fewer }
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, link, count⟩ := rest
    have top := (copyRegs holdT).1
    refine .code path (h1.state.create fixed above ⟨pcT, rfl, link, top, fun _ _ => rfl⟩
      (by decide) count (Nat.pos_of_ne_zero none) (by unfold heapLimit; omega)
      fun v siteV grant stateV => ?_)
    have keepV' : H.Keeps ([] ++ spots R.sp scratchSlots) t.mem v.mem := grant.keeps
    obtain ⟨stackV, copiedV⟩ := h1.next fixed more keepV' (by simp) (by decide) (by decide)
    have h3 : CopyState H S base start R mine k v.mem vals out cap rows new done
        [(v.regs 10, rows[done.length].bytes.length)] := by
      refine ⟨stateV.perm ?_, stackV, copiedV, h.few, h.same, h.even, h.newEven⟩
      simpa [copyBlocks] using (List.perm_append_singleton (v.regs 10,
        rows[done.length].bytes.length) (stackBlocks out cap rows ++
          ((new, 24 * rows.length) :: rowBlocks done))).symm
    have linkedV := fixed.linked.work fixed.ses h3.state.work
    have holdV := backRegs holdT siteV copyOwn
    have sizeV := (siteV.kept 25 (by decide)).trans size
    have some := grant.nonzero
    obtain ⟨pcV, rV, mV⟩ := v
    obtain rfl : pcV = verifyEntry + 772 := siteV.pc
    dsimp only at *
    obtain ⟨-, path1, rfl⟩ := copyGranted (r := rV) linkedV
    obtain ⟨w, path2, pcW, regs, at_, keep', first, last, stop⟩ := copyFill (q := rV 10)
      (l := rows[done.length].bytes.length) linkedV (copyPut holdV)
      rfl sizeV write (header_even h.newEven _)
    refine .code (path1.trans path2) (next w (rV 10) ⟨pcW, regs⟩ at_
      ⟨fun eq => absurd eq none, fun eq => absurd eq some⟩ ⟨first, last, stop⟩ ?_)
    rw [blocks_some none]
    exact h3.store fixed above more keep' (List.forall_mem_singleton.mpr (.inl .refl))

/-- The blocks of the next element are apart from its header. -/
private theorem CopyState.extraApart
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (more : done.length < rows.length) : ∀ b ∈ extra, Apart (nextHeader new done) b :=
  fun b mem =>
    have pairs := List.pairwise_append.mp (List.pairwise_append.mp h.state.work.apart).1
    ((List.pairwise_cons.mp pairs.2.1).1 b (List.mem_append_right _ mem)).mono (h.header more)

/-- The bytes are there. The header is closed and the loop goes on. -/
private theorem copyClose (fixed : VerifyFixed p H lib S base start R)
    (more : done.length < rows.length)
    (h : CopyState H S base start R mine k u.mem vals out cap rows new done
      (scriptBlocks q rows[done.length].bytes.length))
    (above : Above vals)
    (site : CopySite R out new rows.length done.length (verifyEntry + 820) u) (at_ : u.regs 15 = q)
    (size : u.regs 25 = word rows[done.length].bytes.length)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (null : rows[done.length].bytes.length = 0 ↔ q = 0)
    (header : FreshHeader u.mem (nextHeader new done).1 q rows[done.length].bytes.length)
    (data : ShaReply.argument u.mem q (word rows[done.length].bytes.length) =
      rows[done.length].bytes)
    (next : ∀ v row, CopySite R out new rows.length (done.length + 1)
      (verifyEntry + (if done.length + 1 = rows.length then 956 else 834)) v →
      CopyState H S base start R mine k v.mem vals out cap rows new (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have small := short _ (List.getElem_mem more)
  have write := fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), h.header more⟩
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 820 := site.pc
  have hold := site.regs
  dsimp only at *
  have keep : Changes [((nextHeader new done).1 + 8#64, 8)] m
      (storeLE 8 m ((nextHeader new done).1 + 8#64) (q + word rows[done.length].bytes.length)) :=
    storeLE_changes
  have h1 := h.store fixed above more keep (List.forall_mem_singleton.mpr
    (.inl (.at_ (s := nextHeader new done) 8#64 8 (by simp [nextHeader]))))
  obtain ⟨v, path, pcV, regs, same⟩ := copyNext linked hold at_ size write (header_even h.newEven _)
  have step (a : Word) : a + word (24 * done.length) + 24#64 =
      a + word (24 * (done.length + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, X86.Counts.add,
      Nat.mul_add_one]
  have test : (out + word (24 * rows.length) = out + word (24 * done.length) + 24#64) ↔
      done.length + 1 = rows.length := by
    have := h.stack.fits
    have := h.stack.small
    rw [step, BitVec.add_right_inj, ← BitVec.toNat_inj, X86.Counts.value (by omega),
      X86.Counts.value (by omega)]
    omega
  simp only [test] at pcV
  rw [step, step] at regs
  obtain ⟨first, -, last⟩ := header
  refine .code path (next v ⟨q, rows[done.length].bytes.length, rows[done.length].bytes⟩
    ⟨pcV, regs⟩ ?_)
  rw [same]
  refine ⟨?_, h1.stack, h1.copied.snoc ?_, ?_, ?_, h.even, h.newEven⟩
  · have := h1.state
    simpa only [copyBlocks, rowBlocks_snoc, StackRow.blocks, List.append_nil, nextHeader]
      using this
  · refine ⟨?_, ?_, ?_, le_rfl, le_trans small (by decide), null, ?_⟩
    all_goals dsimp only
    · exact (X86.StackReads.topSkips (sp := (nextHeader new done).1) 8#64 (by decide)).trans first
    · exact X86.StackReads.eight ..
    · exact (X86.StackReads.skip (sp := (nextHeader new done).1) 8#64 16#64 (by decide)).trans last
    · refine (slice_congr (by omega) fun i lt => ?_).trans data
      refine keep _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit => ?_))
      have some : rows[done.length].bytes.length ≠ 0 := by omega
      have gap := h.extraApart more (q, rows[done.length].bytes.length) (by
        rw [blocks_some some]
        exact List.mem_singleton_self _)
      exact gap _ (Part.at_ (s := nextHeader new done) 8#64 8 (by simp [nextHeader]) _ hit)
        (hits_offset lt)
  · rw [List.length_append]
    exact more
  · rw [List.length_append, List.map_append, h.same, List.length_singleton,
      List.take_add_one, List.map_append, List.getElem?_eq_getElem more]
    rfl

/-- One turn of the loop copies the next element. -/
theorem copyElement (fixed : VerifyFixed p H lib S base start R)
    (h : CopyState H S base start R mine (k + 1) u.mem vals out cap rows new done [])
    (more : done.length < rows.length) (above : Above vals)
    (site : CopySite R out new rows.length done.length (verifyEntry + 834) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v row, CopySite R out new rows.length (done.length + 1)
      (verifyEntry + (if done.length + 1 = rows.length then 956 else 834)) v →
      CopyState H S base start R mine k v.mem vals out cap rows new (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  refine copyHeader fixed h above more site short fun v q site at_ null header h => ?_
  have linked := fixed.linked.work fixed.ses h.state.work
  have source := h.stack.rows done.length more
  have small := short _ (List.getElem_mem more)
  obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le more h.stack.fits)
  have read := fixed.ses.readable h.state.work (r := (out + word (24 * done.length), 24))
    ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem))), part⟩
  have extra (some : rows[done.length].bytes.length ≠ 0) : (q, rows[done.length].bytes.length) ∈
      scriptBlocks q rows[done.length].bytes.length := by
    rw [blocks_some some]
    exact List.mem_singleton_self _
  have listed {b : Word × Nat} (mem : b ∈ scriptBlocks q rows[done.length].bytes.length) :
      b ∈ copyBlocks out cap rows new done (scriptBlocks q rows[done.length].bytes.length) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  have own : Span p.writable q rows[done.length].bytes.length := by
    by_cases none : rows[done.length].bytes.length = 0
    · rw [none, null.mp none]
      exact ⟨by decide, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    · exact fixed.ses.writable h.state.work (r := (q, rows[done.length].bytes.length))
        ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (listed (extra none))), .refl⟩
  have origin (some : rows[done.length].bytes.length ≠ 0) :
      ∃ b ∈ stackBlocks out cap rows,
        Part (rows[done.length].ptr, rows[done.length].bytes.length) b := by
    obtain ⟨b, mem, part⟩ := source.inside (List.length_pos_iff.mp (Nat.pos_of_ne_zero some))
    exact ⟨b, row_block (List.getElem_mem more) mem, part⟩
  have can : Span p.readable rows[done.length].ptr rows[done.length].bytes.length := by
    by_cases none : rows[done.length].bytes.length = 0
    · rw [none]
      exact ⟨by have := rows[done.length].ptr.isLt; omega,
        fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    · obtain ⟨b, mem, part⟩ := origin none
      exact fixed.ses.readable h.state.work
        (r := (rows[done.length].ptr, rows[done.length].bytes.length))
        ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ mem)), part⟩
  obtain ⟨pcU, r, m⟩ := v
  obtain rfl : pcU = verifyEntry + 788 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, holdT, size, rest⟩ := copyBytes linked hold at_ read (header_even h.even _)
    source.first source.last small can own
  refine .code path ?_
  by_cases few : rows[done.length].bytes.length ≤ 1
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨pcT, r15, same⟩ := rest
    have site' : CopySite R out new rows.length done.length (verifyEntry + 820) t := ⟨pcT, holdT⟩
    by_cases one : rows[done.length].bytes.length = 1
    · simp only [one, ↓reduceIte] at same
      have keep : Changes [(q, 1)] m t.mem := same ▸ storeLE_changes
      have inside : ∀ r ∈ [(q, 1)], ∃ b ∈ scriptBlocks q rows[done.length].bytes.length,
          Part r b := List.forall_mem_singleton.mpr ⟨_, extra (by omega), .head (by omega)⟩
      have held : H.Keeps ([(q, 1)] ++ spots R.sp []) m t.mem :=
        .changes (by simpa [spots] using keep) (List.forall_mem_singleton.mpr
          ((h.state.owned (listed (extra (by omega)))).head 1 (by dsimp only; omega)))
      exact copyClose fixed more (h.store fixed above more keep fun r mem => .inr (inside r mem))
        above site' r15 size short null (h.fresh fixed more held inside (by simp) header)
        (by rw [same]; exact CoreEval.copied_byte one source.data) next
    · have none : rows[done.length].bytes.length = 0 := by omega
      simp only [one, ↓reduceIte] at same
      exact copyClose fixed more (same.symm ▸ h) above site' r15 size short null
        (same.symm ▸ header) (by
          rw [List.length_eq_zero_iff.mp none]
          simp [ShaReply.argument, word]) next
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨pcT, link, r10, r11, r12, same⟩ := rest
    have some : rows[done.length].bytes.length ≠ 0 := by omega
    obtain ⟨pcT', rT, mT⟩ := t
    dsimp only at *
    subst same
    obtain ⟨b, memb, partb⟩ := origin some
    have away : Apart S (rows[done.length].ptr, rows[done.length].bytes.length) :=
      ((h.state.work.away b (List.mem_append_left _
        (List.mem_append_left _ memb))).mono partb).symm
    refine h.state.move fixed above ⟨pcT, rfl, link, (copyRegs holdT).1, fun _ _ => rfl⟩
      (by decide) (lt_of_le_of_lt small (by decide)) r10 r11 r12
      (listed (extra some)) can away fun v siteV at_V keepV sameV stateV => ?_
    have inside : ∀ r ∈ [(q, rows[done.length].bytes.length)],
        ∃ b ∈ scriptBlocks q rows[done.length].bytes.length, Part r b :=
      List.forall_mem_singleton.mpr ⟨_, extra some, .refl⟩
    have headerV := h.fresh (rs := [(q, rows[done.length].bytes.length)]) (os := scratchSlots)
      fixed more keepV inside (by decide) header
    obtain ⟨stackV, copiedV⟩ := h.next (rs := [(q, rows[done.length].bytes.length)])
      (os := scratchSlots) fixed more keepV (fun r mem => .inr (inside r mem)) (by decide)
      (by decide)
    have h3 : CopyState H S base start R mine k v.mem vals out cap rows new done
        (scriptBlocks q rows[done.length].bytes.length) :=
      ⟨stateV, stackV, copiedV, h.few, h.same, h.even, h.newEven⟩
    have dataV := sameV.trans source.data
    have linkedV := fixed.linked.work fixed.ses h3.state.work
    have holdV := backRegs holdT siteV copyOwn
    have sizeV := (siteV.kept 25 (by decide)).trans size
    obtain ⟨pcV, rV, mV⟩ := v
    obtain rfl : pcV = verifyEntry + 818 := siteV.pc
    dsimp only at *
    obtain ⟨-, path', rfl⟩ := copyMoved (r := rV) linkedV
    exact .code path' (copyClose fixed more h3 above ⟨rfl, copyPut holdV⟩ at_V sizeV short null
      headerV dataV next)

/-- The loop copies all remaining elements. -/
theorem copyLoop (fixed : VerifyFixed p H lib S base start R)
    (h : CopyState H S base start R mine (k + left) u.mem vals out cap rows new done [])
    (count : done.length + left = rows.length) (more : 0 < left) (above : Above vals)
    (site : CopySite R out new rows.length done.length (verifyEntry + 834) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v copies, VerifySite R.main (verifyEntry + 956) v → copies.length = rows.length →
      CopyState H S base start R mine k v.mem vals out cap rows new copies [] →
      Served p lib post v) : Served p lib post u := by
  induction left generalizing done u with
  | zero => omega
  | succ left hyp =>
    refine copyElement fixed h (by omega) above site short fun v row site h => ?_
    by_cases last : done.length + 1 = rows.length
    · obtain rfl : left = 0 := by omega
      simp only [last, ↓reduceIte] at site
      exact next v (done ++ [row]) ⟨site.pc, headRegs site.regs⟩ (by simp [last]) h
    · simp only [last, ↓reduceIte] at site
      exact hyp h (by simp; omega) (by omega) (by simpa using site)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
