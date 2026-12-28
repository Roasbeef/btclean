import BtcLean.Impl.ISA.RV64.Chain.Received.DequeShape
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # A `std::deque` of pointers in the memory of Core on RV64

  The object has 80 bytes: the address of the table, its size, and two iterators for the first
  element and for the place behind the last one. An iterator has four pointers: the slot, the
  start and the end of its chunk, and the entry of the table.

  Checked claims:
  * `DequeAt.since`: the deque survives a step that changes or returns other memory in use.
  * `DequeAt.empty`: the deque is empty exactly if the two slots are the same.
  * `DequeAt.pushed`: a new element behind the last one, in a chunk that has room for one more.
  * `DequeAt.popped`: without its first element, which is not the last one of its chunk.
  * `DequeAt.stepped`: without its first element, which is the last one of its chunk.
  * `DequeAt.finished`: the two slots are the same exactly if no element is left.
  * `DequeAt.tail_from`, `deque_apart`: facts about the table and the chunks give facts about
    all parts of the deque.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The object, the table and the chunks of a deque at `d`. -/
def dequeParts (d : Word) (s : DequeShape) : List (Word × Nat) :=
  (d, 80) :: (s.table, 8 * s.size) :: s.chunks.map fun c => (c, 512)

/-- The deque at `d` holds the elements `xs` in the blocks that `s` tells. -/
structure DequeAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (d : Word) (s : DequeShape)
    (xs : List Word) (m : Memory) : Prop where
  /-- The position of the first element is in its chunk. -/
  small : s.offset < 64
  /-- There is one chunk for each 64 positions, and one for the place behind the last element. -/
  count : s.chunks.length = (s.offset + xs.length) / 64 + 1
  /-- The chunks have entries in the table. -/
  fits : s.base + s.chunks.length ≤ s.size
  /-- The table is not too large. -/
  bound : s.size < 2 ^ 32
  /-- The program may use all parts. -/
  own : ∀ q ∈ dequeParts d s, Owned p.readable p.writable 8 q
  /-- All parts are in use. -/
  used : ∀ q ∈ dequeParts d s, H.Owned m q.1 q.2
  /-- The parts do not overlap. -/
  apart : (dequeParts d s).Pairwise Apart
  /-- The table is a block. -/
  tableBlock : s.table ≠ 0#64 ∧ H.block m s.table (8 * s.size)
  /-- So is each chunk. -/
  blocks : ∀ c ∈ s.chunks, c ≠ 0#64 ∧ H.block m c 512
  /-- The address of the table. -/
  table : readLE m d 8 = s.table
  /-- Its size. -/
  size : readLE m (d + 8#64) 8 = BitVec.ofNat 64 s.size
  /-- The slot of the first element. -/
  front : readLE m (d + 16#64) 8 = s.slot s.offset
  /-- The start of its chunk. -/
  frontFirst : readLE m (d + 24#64) 8 = s.chunk 0
  /-- The end of its chunk. -/
  frontLast : readLE m (d + 32#64) 8 = s.chunk 0 + 512#64
  /-- The entry of the table for its chunk. -/
  frontNode : readLE m (d + 40#64) 8 = s.table + BitVec.ofNat 64 (8 * s.base)
  /-- The slot behind the last element. -/
  back : readLE m (d + 48#64) 8 = s.slot (s.offset + xs.length)
  /-- The start of its chunk. -/
  backFirst : readLE m (d + 56#64) 8 = s.chunk (s.chunks.length - 1)
  /-- The end of its chunk. -/
  backLast : readLE m (d + 64#64) 8 = s.chunk (s.chunks.length - 1) + 512#64
  /-- The entry of the table for its chunk. -/
  backNode : readLE m (d + 72#64) 8 =
    s.table + BitVec.ofNat 64 (8 * (s.base + (s.chunks.length - 1)))
  /-- The table has the chunks. -/
  entries : ∀ n c, s.chunks[n]? = some c →
    readLE m (s.table + BitVec.ofNat 64 (8 * (s.base + n))) 8 = c
  /-- The elements. -/
  items : ∀ k x, xs[k]? = some x → readLE m (s.slot (s.offset + k)) 8 = x

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {d x y : Word} {s : DequeShape}
  {xs ys : List Word} {m heap : Memory}

/-- A chunk of the deque is one of its parts. -/
theorem chunk_mem {n : Nat} (lt : n < s.chunks.length) : s.chunk n ∈ s.chunks := by
  rw [DequeShape.chunk, List.getElem?_eq_getElem lt]
  exact List.getElem_mem lt

/-- The block of a chunk is a part of the deque. -/
theorem chunk_part {c : Word} (mem : c ∈ s.chunks) : (c, 512) ∈ dequeParts d s :=
  .tail _ (.tail _ (List.mem_map_of_mem (f := fun c => (c, 512)) mem))

/-- The slot of a position in a chunk is a part of that chunk. -/
theorem deque_slot_part (k : Nat) : Part (s.slot k, 8) (s.chunk (k / 64), 512) :=
  .at_ (s := (s.chunk (k / 64), 512)) (BitVec.ofNat 64 (8 * (k % 64))) 8 (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_of_ble_eq_true (by simp; omega))

/-- An entry of the table is a part of the table. -/
theorem entry_part (h : DequeAt p H d s xs m) {n : Nat} (lt : n < s.size) :
    Part (s.table + BitVec.ofNat 64 (8 * n), 8) (s.table, 8 * s.size) := by
  have bound := h.bound
  refine .at_ (s := (s.table, 8 * s.size)) (BitVec.ofNat 64 (8 * n)) 8 ?_
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A byte of the deque survives a step that changes or returns other memory in use. -/
private theorem part_kept {gone S : List (Word × Nat)} {c : Nat} (h : DequeAt p H d s xs m)
    (step : Since H gone S c m heap) (gap : ∀ q ∈ gone ++ S, ∀ t ∈ dequeParts d s, Apart q t)
    {q t : Word × Nat} (mem : t ∈ dequeParts d s) (part : Part q t) :
    Copy m heap q.1 q.1 q.2 := fun _ lt => by
  exact step.keeps.byte (fun _ lt => (h.used t mem).hit (r := t) (part _ (hits_offset lt)))
    (fun a inside => ((gap a inside t mem).mono_right part).reads) lt

/-- The deque survives a step that changes or returns other memory in use. -/
theorem DequeAt.since {gone S : List (Word × Nat)} {c : Nat} (h : DequeAt p H d s xs m)
    (step : Since H gone S c m heap) (some : ∀ q ∈ gone, 0 < q.2)
    (gap : ∀ q ∈ gone ++ S, ∀ t ∈ dequeParts d s, Apart q t) : DequeAt p H d s xs heap := by
  have object : (d, 80) ∈ dequeParts d s := .head _
  have tableMem : (s.table, 8 * s.size) ∈ dequeParts d s := .tail _ (.head _)
  have field (o : Nat) (fit : o + 8 ≤ 80) :
      readLE heap (d + BitVec.ofNat 64 o) 8 = readLE m (d + BitVec.ofNat 64 o) 8 :=
    read_copied (part_kept h step gap (q := (d + BitVec.ofNat 64 o, 8)) object
      (.at_ (s := (d, 80)) (BitVec.ofNat 64 o) 8 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)))
  have keep (q : Word × Nat) (mem : q ∈ dequeParts d s) (some : 0 < q.2) (nonzero : q.1 ≠ 0#64)
      (live : H.block m q.1 q.2) : H.block heap q.1 q.2 :=
    step.blocks q.1 q.2 some nonzero live fun b inside eq => gap b
      (List.mem_append_left _ inside) q mem q.1
      (by rw [Hits, eq, BitVec.sub_self]; exact ‹∀ q ∈ gone, 0 < q.2› b inside)
      (by simpa [Hits] using some)
  have inside (n : Nat) (c : Word) (at_ : s.chunks[n]? = Option.some c) : n < s.size := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := h.fits
    omega
  have item (k : Nat) (lt : k < xs.length) :
      (s.chunk ((s.offset + k) / 64), 512) ∈ dequeParts d s := by
    have := h.count
    exact chunk_part (chunk_mem (by omega))
  refine { h with
    used := fun q mem i lt => step.used _ (h.used q mem i lt) (outside_iff.mpr fun b back hit =>
      gap b (List.mem_append_left _ back) q mem _ hit (hits_offset lt))
    tableBlock := ⟨h.tableBlock.1, keep _ tableMem (by
      have := h.fits
      have := h.count
      change 0 < 8 * s.size
      omega) h.tableBlock.1 h.tableBlock.2⟩
    blocks := fun c mem => ⟨(h.blocks c mem).1,
      keep _ (chunk_part mem) (Nat.succ_pos 511) (h.blocks c mem).1 (h.blocks c mem).2⟩
    table := ?_, size := ?_, front := ?_, frontFirst := ?_, frontLast := ?_, frontNode := ?_
    back := ?_, backFirst := ?_, backLast := ?_, backNode := ?_
    entries := fun n c at_ => ?_
    items := fun k x at_ => ?_ }
  · have := field 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans h.table
  · exact (field 8 (by decide)).trans h.size
  · exact (field 16 (by decide)).trans h.front
  · exact (field 24 (by decide)).trans h.frontFirst
  · exact (field 32 (by decide)).trans h.frontLast
  · exact (field 40 (by decide)).trans h.frontNode
  · exact (field 48 (by decide)).trans h.back
  · exact (field 56 (by decide)).trans h.backFirst
  · exact (field 64 (by decide)).trans h.backLast
  · exact (field 72 (by decide)).trans h.backNode
  · have := h.fits
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact (read_copied (part_kept h step gap tableMem
      (entry_part h (n := s.base + n) (by omega)))).trans (h.entries n c at_)
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    exact (read_copied (part_kept h step gap (item k lt) (deque_slot_part (s.offset + k)))).trans
      (h.items k x at_)

/-- The object is apart from the table and from each chunk. -/
private theorem parts_apart (h : DequeAt p H d s xs m) :
    Apart (d, 80) (s.table, 8 * s.size) ∧ (∀ c ∈ s.chunks, Apart (d, 80) (c, 512)) ∧
      (∀ c ∈ s.chunks, Apart (s.table, 8 * s.size) (c, 512)) ∧
        (s.chunks.map fun c => (c, 512)).Pairwise Apart := by
  have ⟨one, two⟩ := List.pairwise_cons.mp h.apart
  have ⟨three, four⟩ := List.pairwise_cons.mp two
  exact ⟨one _ (.head _), fun c mem => one _ (.tail _ (List.mem_map_of_mem
    (f := fun c => (c, 512)) mem)), fun c mem => three _ (List.mem_map_of_mem
      (f := fun c => (c, 512)) mem), four⟩

/-- Two chunks with different indexes are apart. -/
private theorem chunks_apart (h : DequeAt p H d s xs m) {i j : Nat} (lt : i < j)
    (inside : j < s.chunks.length) : Apart (s.chunk i, 512) (s.chunk j, 512) := by
  have := List.pairwise_iff_getElem.mp (parts_apart h).2.2.2 i j (by simp; omega)
    (by simpa using inside) lt
  simpa [DequeShape.chunk, List.getElem?_eq_getElem inside,
    List.getElem?_eq_getElem (Nat.lt_trans lt inside)] using this

/-- Two different positions have slots apart from each other. -/
private theorem slots_apart (h : DequeAt p H d s xs m) {i j : Nat} (lt : i < j)
    (inside : j / 64 < s.chunks.length) : Apart (s.slot i, 8) (s.slot j, 8) := by
  rcases Nat.lt_or_ge (i / 64) (j / 64) with far | near
  · exact ((chunks_apart h far inside).mono (deque_slot_part i)).mono_right (deque_slot_part j)
  · have same : i / 64 = j / 64 := by omega
    rw [DequeShape.slot, DequeShape.slot, same]
    exact (slice_apart (by omega) (by omega)).symm

/-- The place behind the last element is the first place exactly for a queue without elements. -/
theorem DequeAt.finished (h : DequeAt p H d s xs m) :
    s.slot (s.offset + xs.length) = s.slot s.offset ↔ xs = [] := by
  constructor
  · intro same
    cases xs with
    | nil => rfl
    | cons x rest =>
      have count := h.count
      have gap := slots_apart h (i := s.offset) (j := s.offset + (x :: rest).length) (by simp)
        (by omega)
      rw [same] at gap
      exact (gap _ (hits_offset (i := 0) (by decide)) (hits_offset (i := 0) (by decide))).elim
  · rintro rfl
    rfl

/-- The table has at least one entry. -/
private theorem table_some (h : DequeAt p H d s xs m) : 0 < 8 * s.size := by
  have : 0 < s.chunks.length := by rw [h.count]; exact Nat.succ_pos _
  have := h.fits
  omega

/-- The deque is empty exactly if the two slots are the same. -/
theorem DequeAt.empty (h : DequeAt p H d s xs m) :
    readLE m (d + 48#64) 8 = readLE m (d + 16#64) 8 ↔ xs = [] := by
  rw [h.back, h.front]
  refine ⟨fun same => ?_, fun none => by rw [none]; rfl⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    have count := h.count
    have apart := slots_apart h (i := s.offset) (j := s.offset + (y :: ys).length)
      (by simp) (by omega)
    rw [same] at apart
    exact absurd (hits_offset (a := s.slot s.offset) (n := 8) (i := 0) (by decide))
      (apart _ (hits_offset (by decide)))

/-- A new element behind the last one, in a chunk that has room for one more. -/
theorem DequeAt.pushed (h : DequeAt p H d s xs m) (room : (s.offset + xs.length) % 64 < 63)
    (stores : Changes [(s.slot (s.offset + xs.length), 8), (d + 48#64, 8)] m heap)
    (item : readLE heap (s.slot (s.offset + xs.length)) 8 = x)
    (cursor : readLE heap (d + 48#64) 8 = s.slot (s.offset + xs.length) + 8#64) :
    DequeAt p H d s (xs ++ [x]) heap := by
  have count := h.count
  have fits := h.fits
  have ⟨beside, object, table, _⟩ := parts_apart h
  have last : (s.offset + xs.length) / 64 < s.chunks.length := by omega
  have mem := chunk_mem (s := s) last
  have cell : Part (s.slot (s.offset + xs.length), 8) (d, 80) → False := fun part =>
    absurd (part _ (hits_offset (i := 0) (by decide)))
      ((object _ mem).symm.mono (deque_slot_part _) _ (hits_offset (by decide)))
  have field : Part (d + 48#64, 8) (d, 80) :=
    .at_ (s := (d, 80)) 48#64 8
      (Nat.le_of_ble_eq_true rfl)
  have step : Since H [] [(s.slot (s.offset + xs.length), 8), (d + 48#64, 8)] 0 m heap := by
    refine .changes stores (List.forall_mem_cons.mpr ⟨fun i lt => ?_,
      List.forall_mem_singleton.mpr fun i lt => ?_⟩)
    · exact (h.used _ (chunk_part mem)).hit (r := (_, 512))
        (deque_slot_part _ _ (hits_offset lt))
    · exact (h.used _ (.head _)).hit (r := (d, 80)) (field _ (hits_offset lt))
  have keep (q : Word × Nat) (one : Apart (s.slot (s.offset + xs.length), 8) q)
      (two : Apart (d + 48#64, 8) q) : readLE heap q.1 q.2 = readLE m q.1 q.2 :=
    read_copied (changes_copy stores (List.forall_mem_cons.mpr
      ⟨one, List.forall_mem_singleton.mpr two⟩))
  have head (o : Nat) (fit : o + 8 ≤ 80) (other : o + 8 ≤ 48 ∨ 56 ≤ o) :
      readLE heap (d + BitVec.ofNat 64 o) 8 = readLE m (d + BitVec.ofNat 64 o) 8 := by
    have part : Part (d + BitVec.ofNat 64 o, 8) (d, 80) :=
      .at_ (s := (d, 80)) (BitVec.ofNat 64 o) 8 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    refine keep (_, 8) (((object _ mem).symm.mono (deque_slot_part _)).mono_right part) ?_
    rcases other with low | high
    · exact slice_apart (a := d) (o := o) (k := 8) (q := 48) (j := 8) low (by omega)
    · exact (slice_apart (a := d) (o := 48) (k := 8) (q := o) (j := 8) high (by omega)).symm
  have length : (xs ++ [x]).length = xs.length + 1 := by simp
  have next : s.slot (s.offset + (xs.length + 1)) = s.slot (s.offset + xs.length) + 8#64 := by
    have same : (s.offset + (xs.length + 1)) / 64 = (s.offset + xs.length) / 64 := by omega
    have more : (s.offset + (xs.length + 1)) % 64 = (s.offset + xs.length) % 64 + 1 := by omega
    rw [DequeShape.slot, DequeShape.slot, same, more, Nat.mul_add, BitVec.ofNat_add,
      ← BitVec.add_assoc]
  refine { h with
    count := by rw [length]; omega
    used := fun q mine => step.owned (h.used q mine)
    tableBlock := ⟨h.tableBlock.1, step.blocks s.table (8 * s.size) (table_some h) h.tableBlock.1
      h.tableBlock.2 (by simp)⟩
    blocks := fun c mine => ⟨(h.blocks c mine).1,
      step.blocks c 512 (by decide) (h.blocks c mine).1 (h.blocks c mine).2 (by simp)⟩
    table := ?_, size := ?_, front := ?_, frontFirst := ?_, frontLast := ?_, frontNode := ?_
    back := by rw [length, next]; exact cursor
    backFirst := ?_, backLast := ?_, backNode := ?_
    entries := fun n c at_ => ?_
    items := fun k y at_ => ?_ }
  · have := head 0 (by decide) (.inl (by decide))
    rw [BitVec.add_zero] at this
    exact this.trans h.table
  · exact (head 8 (by decide) (.inl (by decide))).trans h.size
  · exact (head 16 (by decide) (.inl (by decide))).trans h.front
  · exact (head 24 (by decide) (.inl (by decide))).trans h.frontFirst
  · exact (head 32 (by decide) (.inl (by decide))).trans h.frontLast
  · exact (head 40 (by decide) (.inl (by decide))).trans h.frontNode
  · exact (head 56 (by decide) (.inr (by decide))).trans h.backFirst
  · exact (head 64 (by decide) (.inr (by decide))).trans h.backLast
  · exact (head 72 (by decide) (.inr (by decide))).trans h.backNode
  · have := (List.getElem?_eq_some_iff.mp at_).1
    have part := entry_part h (n := s.base + n) (by omega)
    exact (keep (_, 8) (((table _ mem).symm.mono (deque_slot_part _)).mono_right part)
      ((beside.mono field).mono_right part)).trans (h.entries n c at_)
  · rcases Nat.lt_or_ge k xs.length with old | new
    · rw [List.getElem?_append_left old] at at_
      have chunk : (s.offset + k) / 64 < s.chunks.length := by omega
      exact (keep (_, 8) (slots_apart h (by omega) last).symm
        (((object _ (chunk_mem chunk)).mono field).mono_right (deque_slot_part _))).trans
          (h.items k y at_)
    · rw [List.getElem?_append_right new] at at_
      obtain ⟨zero, rfl⟩ : k - xs.length = 0 ∧ x = y := by
        cases same : k - xs.length with
        | zero => rw [same] at at_; exact ⟨rfl, Option.some.inj at_⟩
        | succ n => rw [same] at at_; cases at_
      rw [show k = xs.length by omega]
      exact item

/-- Without its first element, which is not the last one of its chunk. -/
theorem DequeAt.popped (h : DequeAt p H d s (y :: ys) m) (room : s.offset < 63)
    (stores : Changes [(d + 16#64, 8)] m heap)
    (cursor : readLE heap (d + 16#64) 8 = s.slot s.offset + 8#64) :
    DequeAt p H d { s with offset := s.offset + 1 } ys heap := by
  have count := h.count
  have length : (y :: ys).length = ys.length + 1 := rfl
  have fits := h.fits
  have ⟨beside, object, table, _⟩ := parts_apart h
  have field : Part (d + 16#64, 8) (d, 80) :=
    .at_ (s := (d, 80)) 16#64 8
      (Nat.le_of_ble_eq_true rfl)
  have step : Since H [] [(d + 16#64, 8)] 0 m heap :=
    .changes stores (List.forall_mem_singleton.mpr fun i lt =>
      (h.used _ (.head _)).hit (r := (d, 80)) (field _ (hits_offset lt)))
  have keep (q : Word × Nat) (one : Apart (d + 16#64, 8) q) :
      readLE heap q.1 q.2 = readLE m q.1 q.2 :=
    read_copied (changes_copy stores (List.forall_mem_singleton.mpr one))
  have head (o : Nat) (fit : o + 8 ≤ 80) (other : o + 8 ≤ 16 ∨ 24 ≤ o) :
      readLE heap (d + BitVec.ofNat 64 o) 8 = readLE m (d + BitVec.ofNat 64 o) 8 := by
    refine keep (_, 8) ?_
    rcases other with low | high
    · exact slice_apart (a := d) (o := o) (k := 8) (q := 16) (j := 8) low (by omega)
    · exact (slice_apart (a := d) (o := 16) (k := 8) (q := o) (j := 8) high (by omega)).symm
  have next : ({ s with offset := s.offset + 1 } : DequeShape).slot (s.offset + 1) =
      s.slot s.offset + 8#64 := by
    have same : (s.offset + 1) / 64 = s.offset / 64 := by omega
    have more : (s.offset + 1) % 64 = s.offset % 64 + 1 := by omega
    change s.chunk ((s.offset + 1) / 64) + BitVec.ofNat 64 (8 * ((s.offset + 1) % 64)) = _
    rw [DequeShape.slot, same, more, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  have far (k : Nat) : s.offset + 1 + k = s.offset + (k + 1) := by omega
  refine { h with
    small := by change s.offset + 1 < 64; omega
    count := by change s.chunks.length = (s.offset + 1 + ys.length) / 64 + 1; rw [far]; omega
    used := fun q mine => step.owned (h.used q mine)
    tableBlock := ⟨h.tableBlock.1, step.blocks s.table (8 * s.size) (table_some h) h.tableBlock.1
      h.tableBlock.2 (by simp)⟩
    blocks := fun c mine => ⟨(h.blocks c mine).1,
      step.blocks c 512 (by decide) (h.blocks c mine).1 (h.blocks c mine).2 (by simp)⟩
    table := ?_, size := ?_
    front := cursor.trans next.symm
    frontFirst := ?_, frontLast := ?_, frontNode := ?_, back := ?_
    backFirst := ?_, backLast := ?_, backNode := ?_
    entries := fun n c at_ => ?_
    items := fun k x at_ => ?_ }
  · have := head 0 (by decide) (.inl (by decide))
    rw [BitVec.add_zero] at this
    exact this.trans h.table
  · exact (head 8 (by decide) (.inl (by decide))).trans h.size
  · exact (head 24 (by decide) (.inr (by decide))).trans h.frontFirst
  · exact (head 32 (by decide) (.inr (by decide))).trans h.frontLast
  · exact (head 40 (by decide) (.inr (by decide))).trans h.frontNode
  · refine (head 48 (by decide) (.inr (by decide))).trans (h.back.trans ?_)
    change s.slot (s.offset + (ys.length + 1)) = s.slot (s.offset + 1 + ys.length)
    rw [far]
  · exact (head 56 (by decide) (.inr (by decide))).trans h.backFirst
  · exact (head 64 (by decide) (.inr (by decide))).trans h.backLast
  · exact (head 72 (by decide) (.inr (by decide))).trans h.backNode
  · have : n < s.chunks.length := (List.getElem?_eq_some_iff.mp at_).1
    exact (keep (_, 8) ((beside.mono field).mono_right
      (entry_part h (n := s.base + n) (by omega)))).trans (h.entries n c at_)
  · have lt : k < ys.length := (List.getElem?_eq_some_iff.mp at_).1
    have chunk : (s.offset + (k + 1)) / 64 < s.chunks.length := by omega
    change readLE heap (s.slot (s.offset + 1 + k)) 8 = x
    rw [far]
    exact (keep (_, 8) (((object _ (chunk_mem chunk)).mono field).mono_right
      (deque_slot_part _))).trans (h.items (k + 1) x at_)

/-- Without its first element, which is the last one of its chunk. The program returns the
chunk `c` and continues with the chunk `c'`. It may change other memory `S`, which is the stack
of the function that returns the chunk. -/
theorem DequeAt.stepped {c c' : Word} {rest : List Word} {S : List (Word × Nat)}
    (h : DequeAt p H d s (y :: ys) m) (last : s.offset = 63) (chunks : s.chunks = c :: c' :: rest)
    (step : Since H [(c, 512)] ((d + 16#64, 32) :: S) 0 m heap)
    (gap : ∀ r ∈ S, ∀ t ∈ dequeParts d s, Apart r t)
    (front : readLE heap (d + 16#64) 8 = c') (first : readLE heap (d + 24#64) 8 = c')
    (limit : readLE heap (d + 32#64) 8 = c' + 512#64)
    (node : readLE heap (d + 40#64) 8 = s.table + BitVec.ofNat 64 (8 * (s.base + 1))) :
    DequeAt p H d { s with base := s.base + 1, chunks := c' :: rest, offset := 0 } ys heap := by
  have count := h.count
  have length : (y :: ys).length = ys.length + 1 := rfl
  have fits := h.fits
  have ⟨beside, object, table, pairs⟩ := parts_apart h
  have size : s.chunks.length = rest.length + 2 := by rw [chunks]; rfl
  have field : Part (d + 16#64, 32) (d, 80) :=
    .at_ (s := (d, 80)) 16#64 32
      (Nat.le_of_ble_eq_true rfl)
  have gone : (c, 512) ∈ dequeParts d s := chunk_part (by rw [chunks]; exact .head _)
  have off (b : Word) (mem : b ∈ c' :: rest) : Apart (c, 512) (b, 512) := by
    rw [chunks] at pairs
    exact (List.pairwise_cons.mp pairs).1 _ (List.mem_map_of_mem (f := fun c => (c, 512)) mem)
  have still (b : Word) (mem : b ∈ c' :: rest) : b ∈ s.chunks := by
    rw [chunks]; exact .tail _ mem
  have positive : ∀ b ∈ [(c, 512)], 0 < b.2 := by simp
  have keep (q t : Word × Nat) (mine : t ∈ dequeParts d s) (part : Part q t)
      (one : Apart (c, 512) t) (two : Apart (d + 16#64, 32) q) :
      readLE heap q.1 q.2 = readLE m q.1 q.2 :=
    read_copied fun _ lt => step.keeps.byte
      (fun _ inside => (h.used t mine).hit (r := t) (part _ (hits_offset inside)))
      (fun a inside => (List.forall_mem_cons.mpr ⟨(one.mono_right part),
        List.forall_mem_cons.mpr ⟨two, fun r mem => (gap r mem t mine).mono_right part⟩⟩ :
          ∀ r ∈ (c, 512) :: (d + 16#64, 32) :: S, Apart r q) a inside |>.reads) lt
  have inUse (q : Word × Nat) (mine : q ∈ dequeParts d s) (apart : Apart (c, 512) q) :
      H.Owned heap q.1 q.2 := fun i lt => step.used _ (h.used q mine i lt)
    (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit =>
      apart _ hit (hits_offset lt)))
  have inside (q : Word × Nat)
      (mine : q ∈ dequeParts d { s with base := s.base + 1, chunks := c' :: rest, offset := 0 }) :
      q ∈ dequeParts d s ∧ Apart (c, 512) q := by
    rcases List.mem_cons.mp mine with rfl | mine
    · exact ⟨.head _, (object c (by rw [chunks]; exact .head _)).symm⟩
    rcases List.mem_cons.mp mine with rfl | mine
    · exact ⟨.tail _ (.head _), (table c (by rw [chunks]; exact .head _)).symm⟩
    obtain ⟨b, mem, rfl⟩ := List.mem_map.mp mine
    exact ⟨chunk_part (still b mem), off b mem⟩
  have fewer : (dequeParts d
      { s with base := s.base + 1, chunks := c' :: rest, offset := 0 }).Sublist
        (dequeParts d s) := by
    refine .cons_cons _ (.cons_cons _ ?_)
    change ((c' :: rest).map fun c => (c, 512)).Sublist (s.chunks.map fun c => (c, 512))
    rw [chunks]
    exact .cons _ (List.Sublist.refl _)
  have other (b : Word) (size' : Nat) (apart : Apart (c, 512) (b, size')) (some : 0 < size') :
      ∀ g ∈ [(c, 512)], b ≠ g.1 := List.forall_mem_singleton.mpr fun same => by
    subst same
    exact apart b (by simpa using hits_offset (a := b) (n := 512) (i := 0) (by decide))
      (by simpa using hits_offset (a := b) (i := 0) some)
  have next (k : Nat) :
      ({ s with base := s.base + 1, chunks := c' :: rest, offset := 0 } : DequeShape).slot k =
        s.slot (64 + k) := by
    have one : (64 + k) / 64 = k / 64 + 1 := by omega
    have two : (64 + k) % 64 = k % 64 := by omega
    rw [DequeShape.slot, DequeShape.slot, one, two]
    simp only [DequeShape.chunk, chunks, List.getElem?_cons_succ]
  have place : s.offset + (y :: ys).length = 64 + ys.length := by omega
  have head (o : Nat) (fit : o + 8 ≤ 80) (other : o + 8 ≤ 16 ∨ 48 ≤ o) :
      readLE heap (d + BitVec.ofNat 64 o) 8 = readLE m (d + BitVec.ofNat 64 o) 8 := by
    have part : Part (d + BitVec.ofNat 64 o, 8) (d, 80) :=
      .at_ (s := (d, 80)) (BitVec.ofNat 64 o) 8 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    refine keep (_, 8) (d, 80) (.head _) part (object c (by rw [chunks]; exact .head _)).symm ?_
    rcases other with low | high
    · exact slice_apart (a := d) (o := o) (k := 8) (q := 16) (j := 32) low (by omega)
    · exact (slice_apart (a := d) (o := 16) (k := 32) (q := o) (j := 8) high (by omega)).symm
  have size' : (c' :: rest).length = (ys.length) / 64 + 1 := by
    have : (c :: c' :: rest).length = (s.offset + (y :: ys).length) / 64 + 1 := chunks ▸ count
    rw [place] at this
    simp only [List.length_cons] at this ⊢
    omega
  have tail : s.chunks.length - 1 = (c' :: rest).length - 1 + 1 := by
    rw [chunks]; simp
  have lastChunk : s.chunk (s.chunks.length - 1) =
      ({ s with base := s.base + 1, chunks := c' :: rest, offset := 0 } : DequeShape).chunk
        ((c' :: rest).length - 1) := by
    rw [tail]
    simp only [DequeShape.chunk, chunks, List.getElem?_cons_succ]
  refine
    { small := Nat.zero_lt_succ 63
      count := by
        change (c' :: rest).length = (0 + ys.length) / 64 + 1
        rw [Nat.zero_add]; exact size'
      fits := by
        change s.base + 1 + (c' :: rest).length ≤ s.size
        simp only [List.length_cons] at size ⊢
        omega
      bound := h.bound
      own := fun q mine => h.own q (inside q mine).1
      used := fun q mine => inUse q (inside q mine).1 (inside q mine).2
      apart := h.apart.sublist fewer
      tableBlock := ⟨h.tableBlock.1, step.blocks s.table (8 * s.size) (table_some h) h.tableBlock.1
        h.tableBlock.2 (other _ _ (table c (by rw [chunks]; exact .head _)).symm (table_some h))⟩
      blocks := fun b mem => ⟨(h.blocks b (still b mem)).1, step.blocks b 512 (by decide)
        (h.blocks b (still b mem)).1 (h.blocks b (still b mem)).2
        (other _ _ (off b mem) (by decide))⟩
      table := ?_, size := ?_, front := ?_, frontFirst := first, frontLast := limit
      frontNode := node, back := ?_, backFirst := ?_, backLast := ?_, backNode := ?_
      entries := fun n b at_ => ?_
      items := fun k x at_ => ?_ }
  · have := head 0 (by decide) (.inl (by decide))
    rw [BitVec.add_zero] at this
    exact this.trans h.table
  · exact (head 8 (by decide) (.inl (by decide))).trans h.size
  · exact front.trans (by simp [DequeShape.slot, DequeShape.chunk])
  · refine (head 48 (by decide) (.inr (by decide))).trans (h.back.trans ?_)
    change s.slot (s.offset + (y :: ys).length) =
      ({ s with base := s.base + 1, chunks := c' :: rest, offset := 0 } : DequeShape).slot
        (0 + ys.length)
    rw [next, Nat.zero_add, place]
  · exact (head 56 (by decide) (.inr (by decide))).trans (h.backFirst.trans lastChunk)
  · exact (head 64 (by decide) (.inr (by decide))).trans
      (h.backLast.trans (congrArg (· + 512#64) lastChunk))
  · refine (head 72 (by decide) (.inr (by decide))).trans (h.backNode.trans ?_)
    change _ = s.table + BitVec.ofNat 64 (8 * (s.base + 1 + ((c' :: rest).length - 1)))
    rw [tail]
    exact congrArg (fun n => s.table + BitVec.ofNat 64 (8 * n)) (by omega)
  · have lt : n < (c' :: rest).length := (List.getElem?_eq_some_iff.mp at_).1
    have old : s.chunks[n + 1]? = some b := by rw [chunks]; exact at_
    have one : n + 1 < s.chunks.length := by rw [chunks]; exact Nat.succ_lt_succ lt
    change readLE heap (s.table + BitVec.ofNat 64 (8 * (s.base + 1 + n))) 8 = b
    rw [show s.base + 1 + n = s.base + (n + 1) by omega]
    have part := entry_part h (n := s.base + (n + 1)) (by omega)
    exact (keep (_, 8) _ (.tail _ (.head _)) part (table c (by rw [chunks]; exact .head _)).symm
      ((beside.mono field).mono_right part)).trans (h.entries (n + 1) b old)
  · have lt : k < ys.length := (List.getElem?_eq_some_iff.mp at_).1
    have chunk : (64 + k) / 64 < s.chunks.length := by omega
    have mem : s.chunk ((64 + k) / 64) ∈ c' :: rest := by
      have one : (64 + k) / 64 = k / 64 + 1 := by omega
      rw [one]
      simp only [DequeShape.chunk, chunks, List.getElem?_cons_succ]
      have : k / 64 < (c' :: rest).length := by omega
      rw [List.getElem?_eq_getElem this]
      exact List.getElem_mem this
    change readLE heap (({ s with base := s.base + 1, chunks := c' :: rest, offset := 0 } :
      DequeShape).slot (0 + k)) 8 = x
    rw [Nat.zero_add, next]
    refine (keep (_, 8) _ (chunk_part (still _ mem)) (deque_slot_part _) (off _ mem)
      (((object _ (still _ mem)).mono field).mono_right (deque_slot_part _))).trans ?_
    have := h.items (k + 1) x at_
    rwa [show s.offset + (k + 1) = 64 + k by omega] at this

/-- The table and the chunks of a later deque were parts of the earlier one, apart from its
object, or they have the property `P`. -/
theorem DequeAt.tail_from {s' : DequeShape} {P : Word × Nat → Prop} (h : DequeAt p H d s' xs m)
    (parts : ∀ r ∈ dequeParts d s', r ∈ dequeParts d s ∨ P r) :
    ∀ r ∈ (dequeParts d s').tail, r ∈ (dequeParts d s).tail ∨ P r := by
  intro r mem
  refine (parts r (List.mem_of_mem_tail mem)).imp_left fun old => ?_
  rcases List.mem_cons.mp old with rfl | old
  · have hit : Hits (d, 80) d := by simp [Hits]
    exact absurd hit ((List.pairwise_cons.mp h.apart).1 _ mem d hit)
  · exact old

/-- A part of a range that is clear of the table and the chunks is clear of all parts of the
deque, if it is clear of the object. -/
theorem deque_apart {W Q : Word × Nat}
    (far : ∀ r ∈ (dequeParts d s).tail, Apart W r) (part : Part Q W) (object : Apart Q (d, 80)) :
    ∀ r ∈ dequeParts d s, Apart Q r := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact object
  · exact (far r mem).mono part

end BtcLean.Impl.ISA.RV64.Chain
