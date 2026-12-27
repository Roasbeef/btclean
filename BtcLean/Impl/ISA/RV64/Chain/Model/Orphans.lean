import BtcLean.Impl.ISA.RV64.Chain.Model.Grows
import BtcLean.Impl.ISA.RV64.Chain.Model.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary

/-!
  # A pool that holds one orphan

  This model of btcd's orphan pool holds at most one orphan, in storage at a fixed address. The
  function that adds an orphan drops the old one. The first word says whether there is an orphan.
  Its hash is at the offset 16 and the hash of its parent at the offset 48. Behind them are an
  empty slice, a slice with one element, the element and the orphan.

  Checked claims:
  * `empty_pool`: the storage of an empty pool holds no orphan.
  * `orphanLibrary`: these functions meet the contracts for the orphans.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The storage of the pool. -/
abbrev orphanCell : Word := 0x0f800338#64

/-- The storage of an empty pool: the two slices. -/
def orphanBytes : List (BitVec 8) :=
  le 104 0 ++ (le 8 0x0f8003b8 ++ (le 8 1 ++ (le 8 1 ++ (le 8 0x0f8003c0 ++ le 8 0))))

/-- The parts of the storage that no function changes. -/
def OrphanSlices (m : Memory) : Prop :=
  readLE m 0x0f800390#64 8 = 0#64 ∧ readLE m 0x0f8003a0#64 8 = 0x0f8003b8#64 ∧
    readLE m 0x0f8003a8#64 8 = 1#64 ∧ readLE m 0x0f8003b8#64 8 = 0x0f8003c0#64

/-- The pool with the one orphan at `x`. -/
def oneOrphan (x : Word) (B : BtcLean.Block) : Orphans := fun K =>
  if K = B.header.hash then some (x, B) else none

/-- The pool in the memory `m`. -/
def PoolHolds (m : Memory) (os : List (Word × Nat)) (P : Orphans) : Prop :=
  os = [(orphanCell, 144)] ∧ OrphanSlices m ∧
    (readLE m orphanCell 8 = 0#64 ∧ P = (fun _ => none) ∨
      readLE m orphanCell 8 = 1#64 ∧ ∃ x B, P = oneOrphan x B ∧
        readLE m 0x0f8003c0#64 8 = x ∧
        keyAt m 0x0f800348#64 32 = B.header.hash.bytes.map UInt8.toBitVec ∧
        keyAt m 0x0f800368#64 32 = B.header.prevBlockHash.bytes.map UInt8.toBitVec)

/-- The pool. -/
def orphanPool : OrphanView where
  Part := Empty
  code := nofun
  holds _ m _ os P := PoolHolds m os P
  cost := 0
  deep := 0

/-- `mapaccess2` on the map of the orphans. -/
def orphanFind (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 11 then
    if readLE s.mem orphanCell 8 = 1#64 ∧
      keyAt s.mem 0x0f800348#64 32 = keyAt s.mem (s.regs 12) 32 then 1#64 else 0#64
    else s.regs k, s.mem⟩

/-- `mapaccess1` on the map of the orphans that wait for their parent. -/
def orphanWait (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then
    if readLE s.mem orphanCell 8 = 1#64 ∧
      keyAt s.mem 0x0f800368#64 32 = keyAt s.mem (s.regs 12) 32 then 0x0f8003a0#64
    else 0x0f800388#64
    else s.regs k, s.mem⟩

/-- The storage with the orphan at `x`, which has the header `h`. -/
noncomputable def orphanStore (m : Memory) (x : Word) (h : BlockHeader) : Memory := fun y =>
  if (y - 0x0f800348#64).toNat < 64 then
    ((h.hash.bytes ++ h.prevBlockHash.bytes).map UInt8.toBitVec).getD (y - 0x0f800348#64).toNat 0
  else storeLE 8 (storeLE 8 m orphanCell 1#64) 0x0f8003c0#64 x y

/-- `addOrphanBlock`. -/
noncomputable def orphanAdd (s : State) : State :=
  ⟨s.regs 1, s.regs,
    orphanStore s.mem (s.regs 11) (headerAt s.mem (readLE s.mem (s.regs 11) 8))⟩

variable {serve : Word → State → State} {G : Program} {S : Given} {m : Memory} {a b : Word}

private theorem key_text {K : Hash256} (text : Text G S a K.bytes)
    (still : Still S.I S.start m) : keyAt m a 32 = K.bytes.map UInt8.toBitVec := by
  have size : K.bytes.length = 32 := K.length_val
  refine List.ext_getElem (by simp [keyAt, size]) fun i lt lt' => ?_
  have inside : i < K.bytes.length := by simpa using lt'
  simp only [keyAt, List.getElem_map, List.getElem_range]
  rw [still _ (text.own _ (hits_offset inside)), text.value i inside]

private theorem same_bytes {h h' : Hash256} :
    h.bytes.map UInt8.toBitVec = h'.bytes.map UInt8.toBitVec ↔ h = h' :=
  ⟨fun eq => Subtype.ext (List.map_injective_iff.mpr (fun _ _ => UInt8.toBitVec_inj.mp) eq),
    fun eq => eq ▸ rfl⟩

/-- The new storage. -/
private theorem store_holds (slices : OrphanSlices m) (x : Word) (B : BtcLean.Block) :
    PoolHolds (orphanStore m x B.header) [(orphanCell, 144)] (oneOrphan x B) ∧
      Changes [(orphanCell, 144)] m (orphanStore m x B.header) := by
  have same : ∀ r : Word × Nat, Apart r (0x0f800348#64, 64) →
      Same r (storeLE 8 (storeLE 8 m orphanCell 1#64) 0x0f8003c0#64 x)
        (orphanStore m x B.header) :=
    fun r apart y hit => ite_eq_right (apart y hit)
  have one : B.header.hash.bytes.length = 32 := B.header.hash.length_val
  have two : B.header.prevBlockHash.bytes.length = 32 := B.header.prevBlockHash.length_val
  have key (o : Nat) (bytes : List UInt8) (size : bytes.length = 32) (low : o + 32 ≤ 64)
      (at_ : ∀ i < 32, (B.header.hash.bytes ++ B.header.prevBlockHash.bytes)[o + i]? =
        bytes[i]?) :
      keyAt (orphanStore m x B.header) (0x0f800348#64 + BitVec.ofNat 64 o) 32 =
        bytes.map UInt8.toBitVec := by
    refine List.ext_getElem (by simp [keyAt, size]) fun i lt lt' => ?_
    have inside : i < 32 := by simpa [keyAt] using lt
    have off : (0x0f800348#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i -
        0x0f800348#64).toNat = o + i := by
      bv_omega
    simp only [keyAt, List.getElem_map, List.getElem_range, orphanStore]
    rw [off, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
      at_ i inside, List.getElem?_eq_getElem (by omega)]
    rfl
  have flag : readLE (orphanStore m x B.header) orphanCell 8 = 1#64 := by
    rw [(same (orphanCell, 8) (by region)).read .refl]
    simp only [readMemory]
  have element : readLE (orphanStore m x B.header) 0x0f8003c0#64 8 = x := by
    rw [(same (0x0f8003c0#64, 8) (by region)).read .refl]
    simp only [readMemory]
  have kept (a : Word) (apart : Apart (a, 8) (0x0f800348#64, 64))
      (one : Apart (orphanCell, 8) (a, 8)) (two : Apart (0x0f8003c0#64, 8) (a, 8)) :
      readLE (orphanStore m x B.header) a 8 = readLE m a 8 := by
    rw [(same (a, 8) apart).read .refl]
    exact ((same_store (same_store same_refl one _) two _).read .refl)
  refine ⟨⟨rfl, ?_, .inr ⟨flag, x, B, rfl, element, ?_, ?_⟩⟩, fun y off => ?_⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := slices
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals rw [kept _ (by region) (by region) (by region)]
    all_goals assumption
  · have := key 0 _ one (by omega) fun i lt => by
      rw [Nat.zero_add, List.getElem?_append_left (by omega)]
    rwa [BitVec.add_zero] at this
  · exact key 32 _ two (by omega) fun i lt => by
      rw [List.getElem?_append_right (by omega), one, Nat.add_sub_cancel_left]
  · have out := outside_iff.mp off _ (.head _)
    have apart (a : Word) (part : Part (a, 8) (orphanCell, 144)) : Apart (a, 8) (y, 1) :=
      fun z one two => by
        obtain rfl : z = y := by
          simp only [Hits] at two
          bv_omega
        exact out (part z one)
    refine (ite_eq_right fun hit => out ?_).trans ?_
    · exact (show Part (0x0f800348#64, 64) (orphanCell, 144) by region) y hit
    · exact (same_store (same_store (r := (y, 1)) same_refl (apart _ (by region)) _)
        (apart _ (by region)) _) y (by simp [Hits])

/-- The size of the storage. -/
theorem orphanBytes_length : orphanBytes.length = 144 := by
  simp only [orphanBytes, List.length_append, le_length]

/-- The storage of an empty pool holds no orphan. -/
theorem empty_pool (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800338 orphanBytes) :
    PoolHolds m [(orphanCell, 144)] (fun _ => none) := by
  have h0 : Holds ⟨fun _ => True, m⟩ 0x0f800338 (le 8 0 ++ (le 80 0 ++ (le 8 0 ++ le 8 0))) :=
    at_.left
  have h1 := at_.right
  have h2 := h1.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h0.right
  have h6 := h5.right
  simp only [le_length, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6
  exact ⟨rfl, ⟨h6.left.number (by decide) (by decide), h1.left.number (by decide) (by decide),
    h2.left.number (by decide) (by decide), h4.left.number (by decide) (by decide)⟩,
    .inl ⟨h0.left.number (by decide) (by decide), rfl⟩⟩

/-- These functions meet the contracts for the orphans. -/
theorem orphanLibrary
    (find : ∀ s : State, s.regs 10 = 0x4dbae0#64 → serve 0x1d390#64 s = orphanFind s)
    (wait : ∀ s : State, s.regs 10 = 0x4dbb60#64 → serve 0x1d118#64 s = orphanWait s)
    (add : serve 0x2dbeb8#64 = orphanAdd) : OrphanLibrary (program serve) orphanPool b where
  same := by
    rintro S m m' os P ⟨rfl, slices, held⟩ same
    have all : Same (orphanCell, 144) m m' := same _ (.head _)
    have read (a : Word) (n : Nat) (part : Part (a, n) (orphanCell, 144)) :
        readLE m' a n = readLE m a n := all.read part
    have key (a : Word) (part : Part (a, 32) (orphanCell, 144)) : keyAt m' a 32 = keyAt m a 32 :=
      List.map_congr_left fun i lt => all _ (part _ (hits_offset (List.mem_range.mp lt)))
    refine ⟨rfl, ?_, ?_⟩
    · unfold OrphanSlices at slices ⊢
      rw [read _ _ (by region), read _ _ (by region), read _ _ (by region),
        read _ _ (by region)]
      exact slices
    · rw [read orphanCell 8 (by region), read 0x0f8003c0#64 8 (by region),
        key 0x0f800348#64 (by region), key 0x0f800368#64 (by region)]
      exact held
  extend held _ := held
  find S r m os P K ready arg _ text held := by
    refine leads_served (find _ arg) .refl (Grows.refl.returned rfl rfl ?_)
    have key := key_text text ready.world.still
    obtain ⟨-, -, ⟨zero, rfl⟩ | ⟨set, x, B, rfl, -, hash, -⟩⟩ := held
    · simp [zero, flagWord]
    · simp only [↓reduceIte, set, hash, key, same_bytes, true_and, oneOrphan]
      by_cases eq : B.header.hash = K
      · rw [ite_eq_left eq, ite_eq_left eq.symm]
        rfl
      · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq)]
        rfl
  wait S r m os P K ready arg _ text held := by
    refine leads_served (wait _ arg) .refl (Grows.refl.returned rfl rfl ?_)
    have key := key_text text ready.world.still
    obtain ⟨rfl, ⟨empty, ptr, len, element⟩, held⟩ := held
    have shown (a : Word) (n : Nat) (even : a.toNat % 8 = 0) (fits : a.toNat + n ≤ 2 ^ 64) :
        Shown access.readable 8 (a, n) := ⟨even, fits, fun _ _ => trivial⟩
    have none (ne : ¬(readLE m orphanCell 8 = 1#64 ∧
        keyAt m 0x0f800368#64 32 = keyAt m (r 12) 32))
        (nothing : ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K) :
        OrphanSlice (program serve) [(orphanCell, 144)] P K
          ((orphanWait ⟨0x1d118#64, r, m⟩).regs 10) m := by
      have at_ : (orphanWait ⟨0x1d118#64, r, m⟩).regs 10 = 0x0f800388#64 := by
        simp only [orphanWait, ↓reduceIte, ite_eq_right ne]
      rw [at_]
      exact ⟨shown _ _ (by decide) (by decide), .inl ⟨empty, nothing⟩⟩
    rcases held with ⟨zero, rfl⟩ | ⟨set, x, B, rfl, stored, -, parent⟩
    · exact none (fun h => by simp [zero] at h) fun _ _ _ h => nomatch h
    by_cases eq : B.header.prevBlockHash = K
    · have at_ : (orphanWait ⟨0x1d118#64, r, m⟩).regs 10 = 0x0f8003a0#64 := by
        simp only [orphanWait, ↓reduceIte]
        rw [ite_eq_left ⟨set, by rw [parent, key, eq]⟩]
      change OrphanSlice (program serve) [(orphanCell, 144)] _ _
        ((orphanWait ⟨0x1d118#64, r, m⟩).regs 10) m
      rw [at_]
      refine ⟨shown _ _ (by decide) (by decide), .inr ⟨1, B.header.hash, x, B, Nat.one_pos,
        by decide, len, ?_, ?_, ?_, ?_, ?_, by simp [oneOrphan], eq⟩⟩
      · rw [ptr]
        exact shown _ _ (by decide) (by decide)
      · rw [ptr, element]
        decide
      · rw [ptr, element]
        exact shown _ _ (by decide) (by decide)
      · rw [ptr, element]
        exact ⟨_, .head _, by region⟩
      · rw [ptr, element]
        exact stored
    · refine none (fun h => eq (same_bytes.mp (parent.symm.trans (h.2.trans key)))) ?_
      intro K' y B' one
      simp only [oneOrphan] at one
      split at one
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj one)
        exact eq
      · exact nomatch one
  add S r m x bs hs os P B n ready able _ _ arg box _ _ _ _ _ _ held _ _ := by
    obtain ⟨rfl, slices, -⟩ := held
    have still := ready.world.still
    have pointer : readLE m x 8 = S.data x := read_still still box.own .refl
    have header : headerAt m (S.data x) = B.header := header_eq box.msg.header still
    obtain ⟨holds, writes⟩ := store_holds slices x B
    have run : orphanAdd ⟨0x2dbeb8#64, r, m⟩ = ⟨r 1, r, orphanStore m x B.header⟩ := by
      simp only [orphanAdd, arg, pointer, header]
    have mine : (orphanCell, 144) ∈ blockRanges x bs hs ++ [(orphanCell, 144)] :=
      List.mem_append_right _ (.head _)
    have grows : Grows (r 2) ([(r 2 + 8#64, 16)] ++ (blockRanges x bs hs ++
        [(orphanCell, 144)])) 0 m (orphanStore m x B.header) :=
      .stores writes (fun s one => by
        rw [List.mem_singleton.mp one]
        exact able _ mine) fun s one => by
        rw [List.mem_singleton.mp one]
        exact List.mem_append_right _ mine
    refine leads_served (t := ⟨r 1, r, orphanStore m x B.header⟩) (by rw [add, run])
      grows.frozen ((grows.le (Nat.zero_le _)).returned rfl rfl
        ⟨_, oneOrphan x B, fun s one y hit => ?_, holds, by simp [oneOrphan], fun K e one => ?_⟩)
    · obtain rfl := List.mem_singleton.mp one
      have live := (ready.shown _ mine y hit).live
      exact ⟨(able _ mine y hit).1, (able _ mine y hit).2.1, grows.live y live,
        fun _ => ⟨_, mine, hit⟩⟩
    · simp only [oneOrphan] at one
      split at one
      · exact .inl (by assumption)
      · exact nomatch one

end BtcLean.Impl.ISA.RV64.Chain.Model
