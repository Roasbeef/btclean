import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.ScriptHashCopyCode
import BtcLean.Impl.ISA.X86.ScriptHashCopyState

/-!
  # One element of the stack copy on x86-64

  For each element VerifyScript requests a block, writes a header and copies
  the bytes. An empty element gets no block, and a single byte is copied
  without a call.

  Checked claims:
  * Each turn of the loop copies the next element of the stack.
  * The loop copies the whole stack.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked copied_byte)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out new q src dst pc : Word} {R : VerifyCall}
  {mine extra rs os : List (Word × Nat)} {k l cap left : Nat} {rows done : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {bytes : List UInt8}

/-- The registers in the loop: the old header, the new header and the start
of the new outer block. -/
def CopySite (fs : Word) (R : VerifyCall) (new src dst pc : Word) (v : State) : Prop :=
  v.pc = pc ∧ v.fsBase = fs ∧ v.directionFlag = false ∧ v.regs 4 = R.sp ∧
  v.regs 5 = R.sp + 752#64 ∧ v.regs 15 = R.err ∧ v.regs 3 = src ∧ v.regs 13 = dst ∧
  v.regs 14 = new

/-- Stores to the next header and to new blocks keep the state. -/
private theorem CopyState.store
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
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
      fun o mem => (above o mem).2.2)
  intro r mem
  obtain ⟨b, mem, part⟩ := inside r (by simpa [spots] using mem)
  exact h.state.work.owned ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩

/-- The next header does not change when the new block is filled. -/
private theorem CopyState.headerRead
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start fs R) (more : done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ extra, Part r b)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) (o : Word) (le : o.toNat + 8 ≤ 24) :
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
    (fixed : VerifyFixed p H lib S base start fs R) (more : done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ extra, Part r b)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328)
    (header : FreshHeader m (nextHeader new done).1 q l) :
    FreshHeader heap (nextHeader new done).1 q l := by
  have at_ := h.headerRead fixed more keep own fit
  have zero := at_ 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  exact ⟨zero.trans header.1, (at_ 8#64 (by decide)).trans header.2.1,
    (at_ 16#64 (by decide)).trans header.2.2⟩

/-- The next element has a block and a header. -/
private theorem copyHeader (fixed : VerifyFixed p H lib S base start fs R)
    (h : CopyState H S base start R mine (k + 1) u.mem vals out cap rows new done [])
    (above : Above vals) (more : done.length < rows.length)
    (site : CopySite fs R new (out + word (24 * done.length)) (nextHeader new done).1
      (verifyEntry + 1428) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v q, CopySite fs R new (out + word (24 * done.length)) (nextHeader new done).1
      (verifyEntry + 1366) v → v.regs 1 = q → (rows[done.length].bytes.length = 0 ↔ q = 0) →
      FreshHeader v.mem (nextHeader new done).1 q rows[done.length].bytes.length →
      CopyState H S base start R mine k v.mem vals out cap rows new done
        (scriptBlocks q rows[done.length].bytes.length) → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have room := fixed.frame.room fixed.ses (by decide)
  have source := h.stack.rows done.length more
  have small := short _ (List.getElem_mem more)
  obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le more h.stack.fits)
  have read := fixed.ses.readable h.state.work (r := (out + word (24 * done.length), 24))
    ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem))), part⟩ (by simp)
  have write := fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), h.header more⟩ (by simp [nextHeader])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15, r3, r13, r14⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := copyHead (f := f) (fs := fsV) linked room top r3 r13
    read write source.first source.last small
  have dfT := path.direction.trans df
  have h1 := h.store fixed above more keep (List.forall_mem_singleton.mpr (.inl .refl))
  by_cases none : rows[done.length].bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, r1, r12, regs, same⟩ := rest
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := t
    dsimp only at *
    subst pcT tlsT same
    obtain ⟨-, v, path', pc', tls', regs', keep', first, last, stop⟩ := copyFill (f := fV)
      (fs := fsW) (l := 0) (fixed.linked.work fixed.ses h1.state.work)
      ((regs 13 (by decide) (by decide) (by decide)).trans r13) r1 r12 write
    have at_ (j : Nat) (n1 : j ≠ 1) (n12 : j ≠ 12) (lt : j < 16) : v.regs j = r j :=
      (regs' j n12 lt).trans (regs j n1 n12 lt)
    refine .code (path.trans path') (next v 0 ⟨pc', tls', path'.direction.trans dfT,
      (at_ 4 (by decide) (by decide) (by decide)).trans top,
      (at_ 5 (by decide) (by decide) (by decide)).trans frame,
      (at_ 15 (by decide) (by decide) (by decide)).trans r15,
      (at_ 3 (by decide) (by decide) (by decide)).trans r3,
      (at_ 13 (by decide) (by decide) (by decide)).trans r13,
      (at_ 14 (by decide) (by decide) (by decide)).trans r14⟩
      ((regs' 1 (by decide) (by decide)).trans r1) (by simp [none])
      (none.symm ▸ ⟨first, last, stop⟩) ?_)
    have h2 := h1.store fixed above more keep' (List.forall_mem_singleton.mpr (.inl .refl))
    rw [none]
    exact { h2 with state := h2.state.fewer }
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨call, count⟩ := rest
    have s2 := h1.state.call fixed call above.link fun z mem => (above z mem).2.2
    have h2 := h1.changes (rs := []) (os := [(18446744073709551608#64, 8)]) fixed more
      (linkChanges call) (by simp) (by decide) (by decide) s2.cells
    refine .code path (h2.state.create fixed above call dfT (by decide) count
      (Nat.pos_of_ne_zero none) (by unfold heapLimit; omega) fun v siteV some keepV stateV => ?_)
    have keepV' : H.Keeps ([] ++ spots R.sp scratchSlots) t.mem v.mem := keepV
    obtain ⟨stackV, copiedV⟩ := h2.next fixed more keepV' (by simp) (by decide) (by decide)
    have h3 : CopyState H S base start R mine k v.mem vals out cap rows new done
        [(v.regs 0, rows[done.length].bytes.length)] := by
      refine ⟨stateV.perm ?_, stackV, copiedV, h.few, h.same⟩
      simpa [copyBlocks] using (List.perm_append_singleton (v.regs 0,
        rows[done.length].bytes.length) (stackBlocks out cap rows ++
          ((new, 24 * rows.length) :: rowBlocks done))).symm
    have linkedV := fixed.linked.work fixed.ses h3.state.work
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := keptV
    obtain ⟨-, w, path', pc', tls', r1, regs', keep', first, last, stop⟩ := copyGranted (f := fV)
      (fs := fsW) linkedV (k13.trans r13) rfl k12 write
    refine .code path' (next w (rV 0) ⟨pc', tls', path'.direction.trans dfV,
      (regs' 4 (by decide) (by decide) (by decide)).trans topV,
      (regs' 5 (by decide) (by decide) (by decide)).trans (k5.trans frame),
      (regs' 15 (by decide) (by decide) (by decide)).trans (k15.trans r15),
      (regs' 3 (by decide) (by decide) (by decide)).trans (k3.trans r3),
      (regs' 13 (by decide) (by decide) (by decide)).trans (k13.trans r13),
      (regs' 14 (by decide) (by decide) (by decide)).trans (k14.trans r14)⟩ r1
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
private theorem copyClose (fixed : VerifyFixed p H lib S base start fs R)
    (more : done.length < rows.length)
    (h : CopyState H S base start R mine k u.mem vals out cap rows new done
      (scriptBlocks q rows[done.length].bytes.length))
    (above : Above vals)
    (stop : (32#64, 8, out + word (24 * rows.length)) ∈ vals)
    (site : CopySite fs R new (out + word (24 * done.length)) (nextHeader new done).1
      (verifyEntry + 1400) u) (at_ : u.regs 1 = q)
    (size : u.regs 12 = word rows[done.length].bytes.length)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (null : rows[done.length].bytes.length = 0 ↔ q = 0)
    (header : FreshHeader u.mem (nextHeader new done).1 q rows[done.length].bytes.length)
    (data : ShaReply.argument u.mem q (word rows[done.length].bytes.length) =
      rows[done.length].bytes)
    (next : ∀ v row, CopySite fs R new (out + word (24 * (done.length + 1)))
      (new + word (24 * (done.length + 1)))
      (verifyEntry + (if done.length + 1 = rows.length then 1637 else 1428)) v →
      CopyState H S base start R mine k v.mem vals out cap rows new (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have room := fixed.frame.room fixed.ses (by decide)
  have small := short _ (List.getElem_mem more)
  have write := fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), h.header more⟩ (by simp [nextHeader])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15, r3, r13, r14⟩ := site
  dsimp only at *
  subst pcE tls
  have keep : Changes [((nextHeader new done).1 + 8#64, 8)] m
      (storeLE 8 m ((nextHeader new done).1 + 8#64) (q + word rows[done.length].bytes.length)) :=
    storeLE_changes
  have h1 := h.store fixed above more keep (List.forall_mem_singleton.mpr
    (.inl (.at_ (s := nextHeader new done) 8#64 8 (by simp [nextHeader]))))
  obtain ⟨-, v, path, pc', tls', r3', r13', regs, same⟩ := copyNext (f := f) (fs := fsV) linked
    room frame r3 r13 at_ size write (h1.state.cells _ stop)
  have at_dst : (nextHeader new done).1 = new + word (24 * done.length) := rfl
  have step (a : Word) : a + word (24 * done.length) + 24#64 =
      a + word (24 * (done.length + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add, Nat.mul_add_one]
  have test : (out + word (24 * rows.length) = out + word (24 * done.length) + 24#64) ↔
      done.length + 1 = rows.length := by
    have := h.stack.fits
    have := h.stack.small
    rw [step, BitVec.add_right_inj, ← BitVec.toNat_inj, Counts.value (by omega),
      Counts.value (by omega)]
    omega
  simp only [test] at pc'
  obtain ⟨first, -, last⟩ := header
  have regs4 := (regs 4 (by decide) (by decide) (by decide)).trans top
  have regs5 := (regs 5 (by decide) (by decide) (by decide)).trans frame
  have regs15 := (regs 15 (by decide) (by decide) (by decide)).trans r15
  have regs14 := (regs 14 (by decide) (by decide) (by decide)).trans r14
  refine .code path (next v ⟨q, rows[done.length].bytes.length, rows[done.length].bytes⟩
    ⟨pc', tls', path.direction.trans df, regs4, regs5, regs15, r3'.trans (step out),
      r13'.trans (step new), regs14⟩ ?_)
  rw [same]
  refine ⟨?_, h1.stack, h1.copied.snoc ?_, ?_, ?_⟩
  · have := h1.state
    simpa only [copyBlocks, rowBlocks_snoc, StackRow.blocks, List.append_nil] using this
  · refine ⟨?_, ?_, ?_, le_rfl, le_trans small (by decide), null, ?_⟩
    all_goals dsimp only
    · exact (StackReads.topSkips (sp := (nextHeader new done).1) 8#64 (by decide)).trans first
    · exact StackReads.eight ..
    · exact (StackReads.skip (sp := (nextHeader new done).1) 8#64 16#64 (by decide)).trans last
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
theorem copyElement (fixed : VerifyFixed p H lib S base start fs R)
    (h : CopyState H S base start R mine (k + 1) u.mem vals out cap rows new done [])
    (more : done.length < rows.length) (above : Above vals)
    (stop : (32#64, 8, out + word (24 * rows.length)) ∈ vals)
    (site : CopySite fs R new (out + word (24 * done.length)) (nextHeader new done).1
      (verifyEntry + 1428) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v row, CopySite fs R new (out + word (24 * (done.length + 1)))
      (new + word (24 * (done.length + 1)))
      (verifyEntry + (if done.length + 1 = rows.length then 1637 else 1428)) v →
      CopyState H S base start R mine k v.mem vals out cap rows new (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  refine copyHeader fixed h above more site short fun v q site at_ null header h => ?_
  have linked := fixed.linked.work fixed.ses h.state.work
  have room := fixed.frame.room fixed.ses (by decide)
  have source := h.stack.rows done.length more
  have small := short _ (List.getElem_mem more)
  obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le more h.stack.fits)
  have read := fixed.ses.readable h.state.work (r := (out + word (24 * done.length), 24))
    ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem))), part⟩ (by simp)
  have extra (some : rows[done.length].bytes.length ≠ 0) : (q, rows[done.length].bytes.length) ∈
      scriptBlocks q rows[done.length].bytes.length := by
    rw [blocks_some some]
    exact List.mem_singleton_self _
  have listed {b : Word × Nat} (mem : b ∈ scriptBlocks q rows[done.length].bytes.length) :
      b ∈ copyBlocks out cap rows new done (scriptBlocks q rows[done.length].bytes.length) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  have own : UserSpan p.writable q rows[done.length].bytes.length := by
    by_cases none : rows[done.length].bytes.length = 0
    · rw [none, null.mp none]
      exact ⟨by decide, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    · exact fixed.ses.writable h.state.work (r := (q, rows[done.length].bytes.length))
        ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (listed (extra none))), .refl⟩
        (by dsimp only; omega)
  have origin (some : rows[done.length].bytes.length ≠ 0) :
      ∃ b ∈ stackBlocks out cap rows,
        Part (rows[done.length].ptr, rows[done.length].bytes.length) b := by
    obtain ⟨b, mem, part⟩ := source.inside (List.length_pos_iff.mp (Nat.pos_of_ne_zero some))
    exact ⟨b, row_block (List.getElem_mem more) mem, part⟩
  have can : UserSpan p.readable rows[done.length].ptr rows[done.length].bytes.length := by
    by_cases none : rows[done.length].bytes.length = 0
    · rw [none]
      exact ⟨by have := rows[done.length].ptr.isLt; omega,
        fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    · obtain ⟨b, mem, part⟩ := origin none
      exact fixed.ses.readable h.state.work
        (r := (rows[done.length].ptr, rows[done.length].bytes.length))
        ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ mem)), part⟩
        (by dsimp only; omega)
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨pcE, tls, df, top, frame, r15, r3, r13, r14⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest⟩ := copyBytes (f := f) (fs := fsV) linked room top r3 at_ read
    source.first source.last small can own
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases few : rows[done.length].bytes.length ≤ 1
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, r1, r12, regs, same⟩ := rest
    have site' : CopySite fsV R new (out + word (24 * done.length)) (nextHeader new done).1
        (verifyEntry + 1400) t :=
      ⟨pcT, tlsT, dfT, (regs 4 (by decide) (by decide) (by decide)).trans top,
        (regs 5 (by decide) (by decide) (by decide)).trans frame,
        (regs 15 (by decide) (by decide) (by decide)).trans r15,
        (regs 3 (by decide) (by decide) (by decide)).trans r3,
        (regs 13 (by decide) (by decide) (by decide)).trans r13,
        (regs 14 (by decide) (by decide) (by decide)).trans r14⟩
    by_cases one : rows[done.length].bytes.length = 1
    · simp only [one, ↓reduceIte] at same
      have keep : Changes [(q, 1)] m t.mem := same ▸ storeLE_changes
      have inside : ∀ r ∈ [(q, 1)], ∃ b ∈ scriptBlocks q rows[done.length].bytes.length,
          Part r b := List.forall_mem_singleton.mpr ⟨_, extra (by omega), .head (by omega)⟩
      have held : H.Keeps ([(q, 1)] ++ spots R.sp []) m t.mem :=
        .changes (by simpa [spots] using keep) (List.forall_mem_singleton.mpr
          ((h.state.owned (listed (extra (by omega)))).head 1 (by dsimp only; omega)))
      exact copyClose fixed more (h.store fixed above more keep fun r mem => .inr (inside r mem))
        above stop site' r1 r12 short null (h.fresh fixed more held inside (by simp) header)
        (by rw [same]; exact copied_byte one source.data) next
    · have none : rows[done.length].bytes.length = 0 := by omega
      simp only [one, ↓reduceIte] at same
      exact copyClose fixed more (same.symm ▸ h) above stop site' r1 r12 short null
        (same.symm ▸ header) (by
          rw [List.length_eq_zero_iff.mp none]
          simp [ShaReply.argument, word]) next
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨call, r7, r6, r2⟩ := rest
    have some : rows[done.length].bytes.length ≠ 0 := by omega
    have s2 := h.state.call fixed call above.link fun z mem => (above z mem).2.2
    have link := linkChanges call
    have h2 := h.changes (rs := []) (os := [(18446744073709551608#64, 8)]) fixed more
      link (by simp) (by decide) (by decide) s2.cells
    have headerT := h.fresh (rs := []) (os := [(18446744073709551608#64, 8)]) fixed more
      (.changes link fun r mem => h.state.work.owned ⟨S, List.mem_cons_self,
        (R.slots (os := [(18446744073709551608#64, 8)]) (by decide) r mem).trans
          fixed.frame.inside⟩) (by simp) (by decide) header
    have source' := h2.stack.rows done.length more
    obtain ⟨b, memb, partb⟩ := origin some
    have away : Apart S (rows[done.length].ptr, rows[done.length].bytes.length) :=
      ((h.state.work.away b (List.mem_append_left _
        (List.mem_append_left _ memb))).mono partb).symm
    refine s2.move fixed above call dfT (by decide) (lt_of_le_of_lt small (by decide)) r7 r6 r2
      (listed (extra some)) can away fun v siteV at_V keepV sameV stateV => ?_
    have inside : ∀ r ∈ [(q, rows[done.length].bytes.length)],
        ∃ b ∈ scriptBlocks q rows[done.length].bytes.length, Part r b :=
      List.forall_mem_singleton.mpr ⟨_, extra some, .refl⟩
    have headerV := h2.fresh (rs := [(q, rows[done.length].bytes.length)]) (os := scratchSlots)
      fixed more keepV inside (by decide) headerT
    obtain ⟨stackV, copiedV⟩ := h2.next (rs := [(q, rows[done.length].bytes.length)])
      (os := scratchSlots) fixed more keepV (fun r mem => .inr (inside r mem)) (by decide)
      (by decide)
    have h3 : CopyState H S base start R mine k v.mem vals out cap rows new done
        (scriptBlocks q rows[done.length].bytes.length) :=
      ⟨stateV, stackV, copiedV, h.few, h.same⟩
    have dataV := sameV.trans source'.data
    have linkedV := fixed.linked.work fixed.ses h3.state.work
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := keptV
    obtain ⟨-, w, path', pc', tls', r1, regs', sameW⟩ := copyMoved (r := rV) (f := fV)
      (fs := fsW) linkedV
    refine .code path' (copyClose fixed more (sameW.symm ▸ h3) above stop ⟨pc', tls',
      path'.direction.trans dfV, (regs' 4 (by decide)).trans topV,
      (regs' 5 (by decide)).trans (k5.trans frame), (regs' 15 (by decide)).trans (k15.trans r15),
      (regs' 3 (by decide)).trans (k3.trans r3), (regs' 13 (by decide)).trans (k13.trans r13),
      (regs' 14 (by decide)).trans (k14.trans r14)⟩ (r1.trans at_V)
      ((regs' 12 (by decide)).trans k12) short null (sameW.symm ▸ headerV)
      (sameW.symm ▸ dataV) next)

/-- The loop copies all remaining elements. -/
theorem copyLoop (fixed : VerifyFixed p H lib S base start fs R)
    (h : CopyState H S base start R mine (k + left) u.mem vals out cap rows new done [])
    (count : done.length + left = rows.length) (more : 0 < left) (above : Above vals)
    (stop : (32#64, 8, out + word (24 * rows.length)) ∈ vals)
    (site : CopySite fs R new (out + word (24 * done.length)) (new + word (24 * done.length))
      (verifyEntry + 1428) u)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (next : ∀ v copies, CopySite fs R new (out + word (24 * rows.length))
      (new + word (24 * rows.length)) (verifyEntry + 1637) v → copies.length = rows.length →
      CopyState H S base start R mine k v.mem vals out cap rows new copies [] →
      Served p lib post v) : Served p lib post u := by
  induction left generalizing done u with
  | zero => omega
  | succ left hyp =>
    refine copyElement fixed h (by omega) above stop site short fun v row site h => ?_
    by_cases last : done.length + 1 = rows.length
    · obtain rfl : left = 0 := by omega
      simp only [last, ↓reduceIte] at site
      exact next v (done ++ [row]) site (by simp [last]) h
    · simp only [last, ↓reduceIte] at site
      exact hyp h (by simp; omega) (by omega) (by simpa using site)

end BtcLean.Impl.ISA.X86.ScriptHash
