import BtcLean.Impl.ISA.Core.StackUnits
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreExecuteRowCode
import BtcLean.Impl.ISA.RV64.CoreFrameRows
import BtcLean.Impl.ISA.RV64.CoreRowsInput

/-!
  # The copy of the witness items on RV64

  ExecuteWitnessScript copies the items of its caller into a new script
  stack. For each item it writes a header, requests a block and copies the
  bytes. An empty item gets no block, and a single byte is copied without a
  call.

  Checked claims:
  * Each turn of the loop copies the next item.
  * The loop copies all items.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs copied_byte)
open CoreScriptHash (VerifySite keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {new q src : Word} {C : ExecuteCall}
  {mine extra : List (Word × Nat)} {k left : Nat} {rows done : List StackRow} {m : Memory}
  {u : State} {post : State → Prop}

/-- The facts that hold during the whole call. -/
abbrev ExecuteFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (C : ExecuteCall) : Prop :=
  FrameFixed p H lib S base C.cell executeShape C.sp C.rest

/-- The variables during the copy: the start and the end of the new outer
block are known as well. -/
def ExecuteCall.opened (C : ExecuteCall) (new : Word) (n : Nat) : List (Word × Nat × Word) :=
  (32#64, 8, new) :: (48#64, 8, new + word (24 * n)) :: C.cells

/-- They are above the stack of the storage calls. -/
theorem opened_clear {n : Nat} : Clearance executeShape (C.opened new n) := by
  simp only [Clearance, ExecuteCall.opened, ExecuteCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- The copy after the items `done`. -/
abbrev ExecuteCopy {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (new : Word)
    (rows done : List StackRow) (extra : List (Word × Nat)) : Prop :=
  RowCopy H S base start executeShape C.sp C.rest mine k m (C.opened new rows.length) new rows
    done extra

/-- The registers at the item with the number `i`. -/
abbrev ExecuteCall.turn (C : ExecuteCall) (src new : Word) (n i : Nat) : List (Nat × Word) :=
  C.copying (src + word (24 * i)) (new + word (24 * i)) (src + word (24 * n))

/-- The place of the next item. -/
theorem nextRow (a : Word) (n : Nat) :
    a + word (24 * n) + 24#64 = a + word (24 * (n + 1)) := by
  rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, X86.Counts.add, Nat.mul_add_one]

/-- The next header can be written. -/
private theorem headerWrite (fixed : ExecuteFixed p H lib S base C)
    (h : ExecuteCopy H S base start C mine k m new rows done extra)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512) :
    Span p.writable (nextHeader new done).1 24 :=
  fixed.ses.writable h.state.work (r := nextHeader new done)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self),
      nextHeader_part more few⟩

/-- The bytes are there. The header is closed and the loop goes on. -/
private theorem rowClose (fixed : ExecuteFixed p H lib S base C) (linked : Linked p base)
    (more : done.length < rows.length) (few : rows.length ≤ 8000512)
    (small : rows[done.length].bytes.length ≤ 4000000) (newEven : new.toNat % 8 = 0)
    (h : ExecuteCopy H S base start C mine k u.mem new rows done
      (scriptBlocks q rows[done.length].bytes.length)) {at_ : Nat}
    (site : VerifySite (C.turn src new rows.length done.length) (executeEntry + BitVec.ofNat 64 at_)
      u) (which : at_ = 166 ∨ at_ = 208) (block : u.regs 26 = q)
    (size : u.regs 18 = word rows[done.length].bytes.length)
    (null : rows[done.length].bytes.length = 0 ↔ q = 0)
    (header : FreshHeader u.mem (nextHeader new done).1 q rows[done.length].bytes.length)
    (data : ShaReply.argument u.mem q (word rows[done.length].bytes.length) =
      rows[done.length].bytes)
    (next : ∀ v row, VerifySite (C.turn src new rows.length (done.length + 1))
        (executeEntry + (if done.length + 1 = rows.length then 222 else 180)) v →
      ExecuteCopy H S base start C mine k v.mem new rows (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have code := linked.work fixed.ses h.state.work
  have write := headerWrite fixed h more few
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, regs⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨v, path, pc', regs', same⟩ := rowNext code regs block size write
    (rowEven newEven _ (by omega)) at_ which
  have test : (src + word (24 * rows.length) = src + word (24 * done.length) + 24#64) ↔
      done.length + 1 = rows.length := by
    rw [nextRow, BitVec.add_right_inj, ← BitVec.toNat_inj, X86.Counts.value (by omega),
      X86.Counts.value (by omega)]
    omega
  simp only [test] at pc'
  have h1 := h.store fixed opened_clear more few (storeLE_changes (a := (nextHeader new done).1 +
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
    refine ⟨?_, X86.StackReads.eight .., ?_, le_rfl, small, null, ?_⟩
    all_goals dsimp only
    · exact (X86.StackReads.topSkips (sp := (nextHeader new done).1) 8#64 (by decide)).trans first
    · exact (X86.StackReads.skip (sp := (nextHeader new done).1) 8#64 16#64 (by decide)).trans last
    · refine (slice_congr (by omega) fun i lt => ?_).trans data
      refine storeLE_changes _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit => ?_))
      exact gap (by omega) _ (Part.at_ (s := nextHeader new done) 8#64 8 (by simp [nextHeader]) _
        hit) (hits_offset lt)
  have h2 := h1.snoc (row := ⟨q, _, rows[done.length].bytes⟩) more row rfl
  rw [nextRow, nextRow] at regs'
  exact .code path (next v _ ⟨pc', regs'⟩ (same.symm ▸ h2))

/-- One turn of the loop copies the next item. -/
theorem copyRow (fixed : ExecuteFixed p H lib S base C) (linked : Linked p base)
    (input : RowsInput H p.readable S base src rows) (newEven : new.toNat % 8 = 0)
    (more : done.length < rows.length)
    (h : ExecuteCopy H S base start C mine (k + units rows[done.length].bytes.length) u.mem new
      rows done [])
    (site : VerifySite (C.turn src new rows.length done.length) (executeEntry + 180) u)
    (next : ∀ v row, VerifySite (C.turn src new rows.length (done.length + 1))
        (executeEntry + (if done.length + 1 = rows.length then 222 else 180)) v →
      ExecuteCopy H S base start C mine k v.mem new rows (done ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have few := input.few.trans (show 4000000 ≤ 8000512 by decide)
  have source := input.now h.state.work more
  have small := source.small
  have write := headerWrite fixed h more few
  have code := linked.work fixed.ses h.state.work
  have even1 := source.even
  have even2 : (nextHeader new done).1.toNat % 8 = 0 := rowEven newEven done.length (by omega)
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, regs, keep, r18, rest⟩ := rowHead code hold source.read even1 write even2
    source.first source.last small
  refine .code path ?_
  by_cases none : rows[done.length].bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, r26, header⟩ := rest
    have h1 := h.store fixed opened_clear more few keep (List.forall_mem_singleton.mpr
      (.inl .refl))
    refine rowClose (q := 0) (at_ := 208) fixed linked more few small newEven (by
      rw [none]
      exact ⟨h1.state.fewer, h1.copied, h1.same⟩) ⟨pcT, regs⟩ (.inr rfl) r26 r18
      (by simp [none]) (none.symm ▸ header) ?_ next
    rw [List.length_eq_zero_iff.mp none]
    simp [ShaReply.argument, word]
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, link, count⟩ := rest
    have h1 := h.store fixed opened_clear more few keep (List.forall_mem_singleton.mpr
      (.inl .refl))
    refine h1.createLarge fixed opened_clear few ⟨pcT, rfl, link, (copyingRegs regs).1,
      fun _ _ => rfl⟩ (by decide) count (Nat.pos_of_ne_zero none) (small.trans (by decide))
      fun v site some _ h2 => ?_
    have source := input.now h2.state.work more
    have write := headerWrite fixed h2 more few
    have code := linked.work fixed.ses h2.state.work
    have own := fixed.ses.writable h2.state.work (r := (v.regs 10, rows[done.length].bytes.length))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_singleton_self _)))), .refl⟩
    have holdV := returnRegs regs site copyingOwn
    have sizeV := (site.kept 18 (by decide)).trans r18
    obtain ⟨pcV, rV, mV⟩ := v
    obtain ⟨pcE, -, -⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨w, path, regsW, r26, r18, heap', keep', header, rest⟩ := rowGranted code holdV rfl
      sizeV source.read even1 write even2 source.first source.last small source.source own none
    have h3 := h2.store fixed opened_clear more few keep' (List.forall_mem_singleton.mpr
      (.inl .refl))
    have null : rows[done.length].bytes.length = 0 ↔ rV 10 = 0 :=
      ⟨fun eq => absurd eq none, fun eq => absurd eq some⟩
    have data := (input.now h3.state.work more).data
    refine .code path ?_
    by_cases one : rows[done.length].bytes.length = 1
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨pcW, same⟩ := rest
      have keepW : Changes [(rV 10, 1)] heap' w.mem := same ▸ storeLE_changes
      have inside : ∀ r ∈ [(rV 10, 1)], ∃ b ∈ [(rV 10, rows[done.length].bytes.length)],
          Part r b := List.forall_mem_singleton.mpr
        ⟨_, List.mem_singleton_self _, .head (by omega)⟩
      have h4 := h3.store fixed opened_clear more few keepW fun r mem => .inr (inside r mem)
      have headerW := h3.header (rs := [(rV 10, 1)]) (os := []) fixed more few
        (h3.state.own fixed (by simpa [spots] using keepW) (copyBlocks_parts more few
          fun r mem => .inr (inside r mem)) (by simp [FrameShape.Fits])) inside
        (by simp [FrameShape.Fits]) header
      exact rowClose (at_ := 166) fixed linked more few small newEven
        (by rw [blocks_some none]; exact h4) ⟨pcW, regsW⟩ (.inl rfl) r26 r18 null headerW
        (by rw [same]; exact copied_byte one data) next
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨pcW, link, r10, r11, r12, same⟩ := rest
      have away := input.rowAway _ (List.getElem_mem more)
      refine h3.move (s := .move) fixed opened_clear more few ⟨pcW, same, link,
        (copyingRegs regsW).1, fun _ _ => rfl⟩ (.inl rfl) (by decide) (by omega) r10 r11 r12
        (List.mem_singleton_self _) source.source away header fun x site at_ moved header h4 => ?_
      have dataX := moved.trans ((congrArg (fun z => ShaReply.argument z _ _) same).trans data)
      exact rowClose (at_ := 166) fixed linked more few small newEven
        (by rw [blocks_some none]; exact h4) ⟨site.pc, returnRegs regsW site copyingOwn⟩
        (.inl rfl) ((site.kept 26 (by decide)).trans r26) ((site.kept 18 (by decide)).trans r18)
        null header dataX next

/-- The loop copies all remaining items. -/
theorem copyRows (fixed : ExecuteFixed p H lib S base C) (linked : Linked p base)
    (input : RowsInput H p.readable S base src rows) (newEven : new.toNat % 8 = 0)
    (count : done.length + left = rows.length) (more : 0 < left)
    (h : ExecuteCopy H S base start C mine (k + rowUnits (rows.drop done.length)) u.mem new rows
      done [])
    (site : VerifySite (C.turn src new rows.length done.length) (executeEntry + 180) u)
    (next : ∀ v copies, VerifySite (C.turn src new rows.length rows.length) (executeEntry + 222) v →
      copies.length = rows.length → ExecuteCopy H S base start C mine k v.mem new rows copies [] →
      Served p lib post v) : Served p lib post u := by
  induction left generalizing done u with
  | zero => omega
  | succ left hyp =>
    rw [rowUnits_drop (by omega), ← Nat.add_assoc] at h
    refine copyRow fixed linked input newEven (by omega) h site fun v row site h1 => ?_
    by_cases last : done.length + 1 = rows.length
    · obtain rfl : left = 0 := by omega
      simp only [last, ↓reduceIte] at site
      exact next v (done ++ [row]) site (by simp [last]) ⟨h1.state.fewer, h1.copied, h1.same⟩
    · simp only [last, ↓reduceIte] at site
      have more : (done ++ [row]).length = done.length + 1 := by simp
      exact hyp (done := done ++ [row]) (by omega) (by omega) (by rwa [more])
        (by rw [more]; exact site)

end BtcLean.Impl.ISA.RV64.CoreWitness
