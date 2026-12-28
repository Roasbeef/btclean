import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.X86.Chain.Disconnect.UndoData
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Walk

/-!
# The undo data while a block is disconnected

`DisconnectBlock` moves the coins of the undo data into the view, one after the other. A coin
that has not moved is a coin object with its script. A coin that has moved has no script block
of its own, or it still has the block that the view did not take. In both states the
destructor of the vector can free it.

Checked claims:

* `UndoNow.through`: the undo data survives a step of the view that leaves it alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinLeft Spread TempCoin Through UndoHead coinBlock copy_slice
  mem_block outside_apart part_slice taken_part undoRanges undoBlocks)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The undo data during the disconnection. Its vector is at `u` with the block of rows at
`b`. The view has the ranges `F`. The coin `j` of row `k` has not moved yet if `whole k j`. -/
structure UndoNow (p : Permissions) (H : Heap (UserData p)) (u b : Word) (cap : Nat)
    (rows : List UndoRow) (F : List (Word × Nat)) (whole : Nat → Nat → Prop) (m : Memory) :
    Prop where
  /-- The header of the vector. -/
  head : readLE m u 8 = b ∧ readLE m (u + 8#64) 8 = b + BitVec.ofNat 64 (24 * rows.length) ∧
    readLE m (u + 16#64) 8 = b + BitVec.ofNat 64 (24 * cap)
  /-- The block of the rows. -/
  live : H.block m b (24 * cap)
  /-- The header of the vector of each row. -/
  headers : ∀ k, ∀ lt : k < rows.length, UndoHead (b + BitVec.ofNat 64 (24 * k)) rows[k].data
    rows[k].cap rows[k].coins.length m
  /-- The block of each row. -/
  blocks : ∀ row ∈ rows, H.block m row.data (48 * row.cap)
  /-- The coins that have not moved. -/
  fresh : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length, whole k j →
    TempCoin (user p) H (rows[k].data + BitVec.ofNat 64 (48 * j)) rows[k].coins[j].1
      rows[k].coins[j].2 m
  /-- The coins that have moved. -/
  moved : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length, ¬whole k j →
    CoinLeft H (rows[k].data + BitVec.ofNat 64 (48 * j)) rows[k].coins[j].1
      rows[k].coins[j].2 F m
  /-- The blocks of the vectors are apart from the view. -/
  off : ∀ g ∈ (b, 24 * cap) :: rows.map (fun row => (row.data, 48 * row.cap)),
    ∀ f ∈ F, Apart f g
  /-- So are the script blocks of the coins that have not moved. -/
  scripts : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length, whole k j →
    ∀ g ∈ coinBlock rows[k].coins[j].2 rows[k].coins[j].1, ∀ f ∈ F, Apart f g

variable {p : Permissions} {H : Heap (UserData p)} {u b : Word} {cap : Nat} {rows : List UndoRow}
  {F F' T : List (Word × Nat)} {whole : Nat → Nat → Prop} {R : Memory → Nat → Prop} {c : Nat}
  {m heap : Memory}

/-- What is left of a moved coin survives a step of the view. The step may also take the
blocks `B`, which are apart from the coin, into its ranges. -/
theorem CoinLeft.through {a d : Word} {coin : Coin} {B : List (Word × Nat)}
    (h : CoinLeft H a coin d F m) (step : Through H R (F ++ B) T c m heap)
    (spread : Spread H m (F ++ B) F') (taken : H.Owned m a 48)
    (slot : ∀ q ∈ F ++ B ++ T, Apart q (a, 48))
    (blocks : ∀ g ∈ coinBlock d coin, ∀ q ∈ B ++ T, Apart q g)
    (valid : ∀ g ∈ coinBlock d coin, g.1 ≠ 0#64) : CoinLeft H a coin d F' heap := by
  have copy : Copy m heap a a 48 := step.copy taken slot
  have size : readLE heap (a + 36#64) 4 = readLE m (a + 36#64) 4 :=
    read_copied (copy_slice copy (o := 36) (k := 4) (by omega))
  rcases h with ⟨k, le, eq⟩ | ⟨k, small, long, eq, g, mem, ptr, live, off⟩
  · exact .inl ⟨k, le, size.trans eq⟩
  have pos : 0 < g.2 := by
    obtain ⟨more, rfl⟩ := mem_block.mp mem
    exact lt_trans (by decide : 0 < 28) more
  have own : H.Owned m g.1 g.2 := Heap.block_owned live
  have all : ∀ q ∈ F ++ B, Apart q g := List.forall_mem_append.mpr
    ⟨off, fun q inside => blocks g mem q (List.mem_append_left _ inside)⟩
  have now : H.block heap g.1 g.2 := step.blocks _ _ pos (valid g mem) live
    (outside_apart (a := g.1) (n := g.2) all (by rw [Hits, BitVec.sub_self]; exact pos))
  exact .inr ⟨k, small, long, size.trans eq, g, mem,
    (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans ptr, now,
    spread.apart own all⟩

/-- The undo data survives a step of the view. The step may change the frames `T`, which are
apart from the undo data except for the coins `gone`. Those coins have moved. The view may
also take their script blocks `B`. -/
theorem UndoNow.through {m₁ : Memory} {B : List (Word × Nat)}
    (h : UndoNow p H u b cap rows F whole m)
    (was : UndoData p H u b cap rows m₁) (step : Through H R (F ++ B) T c m heap)
    (spread : Spread H m (F ++ B) F') (gone : Nat → Nat → Prop) (mine : H.Owned m u 24)
    (lentHead : ∀ q ∈ B, Apart q (u, 24)) (lentVector : ∀ q ∈ B, Apart q (b, 24 * cap))
    (lentRows : ∀ q ∈ B, ∀ row ∈ rows, Apart q (row.data, 48 * row.cap))
    (lentScripts : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length,
      ¬gone k j → ∀ g ∈ coinBlock rows[k].coins[j].2 rows[k].coins[j].1, ∀ q ∈ B, Apart q g)
    (headF : ∀ f ∈ F, Apart f (u, 24)) (head : ∀ q ∈ T, Apart q (u, 24))
    (vector : ∀ q ∈ T, Apart q (b, 24 * cap))
    (slots : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length, ¬gone k j →
      ∀ q ∈ T, Apart q (rows[k].data + BitVec.ofNat 64 (48 * j), 48))
    (scripts : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length, ¬gone k j →
      ∀ g ∈ coinBlock rows[k].coins[j].2 rows[k].coins[j].1, ∀ q ∈ T, Apart q g)
    (left : ∀ k, ∀ lt : k < rows.length, ∀ j, ∀ more : j < rows[k].coins.length, gone k j →
      CoinLeft H (rows[k].data + BitVec.ofNat 64 (48 * j)) rows[k].coins[j].1
        rows[k].coins[j].2 F' heap) :
    UndoNow p H u b cap rows F' (fun k j => whole k j ∧ ¬gone k j) heap := by
  have rowOff : ∀ row ∈ rows, ∀ f ∈ F, Apart f (row.data, 48 * row.cap) := fun row mem =>
    h.off _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, mem, rfl⟩))
  have vectorOwn : H.Owned m b (24 * cap) := Heap.block_owned h.live
  have rowOwn : ∀ row ∈ rows, H.Owned m row.data (48 * row.cap) := fun row mem =>
    Heap.block_owned (h.blocks row mem)
  have vectorAll : ∀ f ∈ F ++ B, Apart f (b, 24 * cap) :=
    List.forall_mem_append.mpr ⟨h.off _ (.head _), lentVector⟩
  have rowAll : ∀ row ∈ rows, ∀ f ∈ F ++ B, Apart f (row.data, 48 * row.cap) := fun row mem =>
    List.forall_mem_append.mpr ⟨rowOff row mem, fun q inside => lentRows q inside row mem⟩
  have keep : ∀ a n, 0 < n → a ≠ 0#64 → H.block m a n → (∀ f ∈ F ++ B, Apart f (a, n)) →
      H.block heap a n := fun a n pos nonzero live off =>
    step.blocks a n pos nonzero live
      (outside_apart (a := a) (n := n) off (by rw [Hits, BitVec.sub_self]; exact pos))
  have vectorCopy : Copy m heap b b (24 * cap) := step.copy vectorOwn fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact vectorAll q mem
    · exact vector q mem
  have headCopy : Copy m heap u u 24 := step.copy mine fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact headF q mem
      · exact lentHead q mem
    · exact head q mem
  have inside : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length,
      Part (rows[k].data + BitVec.ofNat 64 (48 * j), 48) (rows[k].data, 48 * rows[k].cap) := by
    intro k lt j more
    have := (was.coins _ (List.getElem_mem lt)).fit
    exact part_slice (by omega)
  have slotOwn : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length,
      H.Owned m (rows[k].data + BitVec.ofNat 64 (48 * j)) 48 := fun k lt j more =>
    taken_part (rowOwn _ (List.getElem_mem lt)) (inside k lt j more)
  have slot : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length, ¬gone k j →
      ∀ q ∈ F ++ B ++ T, Apart q (rows[k].data + BitVec.ofNat 64 (48 * j), 48) := by
    intro k lt j more stays q mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (rowAll _ (List.getElem_mem lt) q mem).mono_right (inside k lt j more)
    · exact slots k lt j more stays q mem
  refine ⟨?_, keep _ _ (by have := was.some; omega) was.nonzero h.live vectorAll, ?_,
    fun row mem => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨one, two, three⟩ := h.head
    exact ⟨by rv_fact, by rv_fact, by rv_fact⟩
  · intro k lt
    have := was.fit
    exact (h.headers k lt).copied (copy_slice vectorCopy (o := 24 * k) (k := 24) (by omega))
  · have := (was.coins row mem).some
    exact keep _ _ (by omega) (was.coins row mem).nonzero (h.blocks row mem) (rowAll row mem)
  · intro k lt j more now
    refine (h.fresh k lt j more now.1).through step (slot k lt j more now.2) fun g mem q found => ?_
    rcases List.mem_append.mp found with found | found
    · rcases List.mem_append.mp found with found | found
      · exact h.scripts k lt j more now.1 g mem q found
      · exact lentScripts k lt j more now.2 g mem q found
    · exact scripts k lt j more now.2 g mem q found
  · intro k lt j more now
    by_cases moved : gone k j
    · exact left k lt j more moved
    have valid := ((was.coins _ (List.getElem_mem lt)).rows j more).valid
    exact CoinLeft.through (h.moved k lt j more fun whole => now ⟨whole, moved⟩) step spread
      (slotOwn k lt j more) (slot k lt j more moved) (fun g mem => List.forall_mem_append.mpr
        ⟨lentScripts k lt j more moved g mem, scripts k lt j more moved g mem⟩) valid
  · intro g mem
    rcases List.mem_cons.mp mem with rfl | inside'
    · exact spread.apart vectorOwn vectorAll
    obtain ⟨row, found, rfl⟩ := List.mem_map.mp inside'
    exact spread.apart (rowOwn row found) (rowAll row found)
  · intro k lt j more now g mem
    exact spread.apart ((h.fresh k lt j more now.1).block_taken g mem)
      (List.forall_mem_append.mpr ⟨h.scripts k lt j more now.1 g mem,
        lentScripts k lt j more now.2 g mem⟩)

/-- A step of the view and of parts of the stack keeps the undo data, if its blocks are
apart from the stack and the step does not write the header of the vector. -/
theorem UndoNow.stack_step {m₁ : Memory} {r : Nat → Word} {u : Word}
    (h : UndoNow p H u b cap rows F whole m) (was : UndoData p H u b cap rows m₁)
    (apart : ∀ g ∈ undoDataRanges b cap rows, Apart (disconnectStack r) g)
    (step : Through H R F T c m heap) (spread : Spread H m F F') (mine : H.Owned m u 24)
    (headF : ∀ f ∈ F, Apart f (u, 24))
    (inside : ∀ q ∈ T, Part q (disconnectStack r)) (head : ∀ q ∈ T, Apart q (u, 24)) :
    UndoNow p H u b cap rows F' whole heap := by
  have rowRange : ∀ k, ∀ lt : k < rows.length, ∀ g ∈ rows[k].ranges,
      g ∈ undoDataRanges b cap rows := fun k lt g mem =>
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rows[k], List.getElem_mem lt, mem⟩)
  have slots : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length,
      ∀ q ∈ T, Apart q (rows[k].data + BitVec.ofNat 64 (48 * j), 48) := by
    intro k lt j more q mem
    have fit := (was.coins _ (List.getElem_mem lt)).fit
    exact ((apart _ (rowRange k lt _ (.head _))).mono (inside q mem)).mono_right
      (part_slice (by omega))
  rw [← List.append_nil F] at step spread
  have none : ∀ q ∈ ([] : List (Word × Nat)), ∀ a : Word × Nat, Apart q a := by simp
  have all := h.through was step spread (fun _ _ => False) mine (fun q mem => none q mem _)
    (fun q mem => none q mem _) (fun q mem _ _ => none q mem _)
    (fun _ _ _ _ _ g _ q mem => none q mem g) headF head
    (fun q mem => (apart _ (.head _)).mono (inside q mem))
    (fun k lt j more _ => slots k lt j more)
    (fun k lt j more _ g here q mem => (apart g (rowRange k lt g (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem more, here⟩)))).mono (inside q mem))
    (fun _ _ _ _ no => no.elim)
  have same : (fun k j => whole k j ∧ ¬False) = whole := by
    funext k j
    simp
  rwa [same] at all

/-- The predicate matters only for the coins that the rows have. -/
theorem UndoNow.congr {whole' : Nat → Nat → Prop} (h : UndoNow p H u b cap rows F whole m)
    (same : ∀ k, ∀ lt : k < rows.length, ∀ j < rows[k].coins.length, (whole k j ↔ whole' k j)) :
    UndoNow p H u b cap rows F whole' m :=
  { h with
    fresh := fun k lt j more now => h.fresh k lt j more ((same k lt j more).mpr now)
    moved := fun k lt j more now =>
      h.moved k lt j more fun was => now ((same k lt j more).mp was)
    scripts := fun k lt j more now => h.scripts k lt j more ((same k lt j more).mpr now) }

/-- The blocks of the undo data are apart from each other. -/
theorem UndoData.pieces (h : UndoData p H u b cap rows m) :
    (∀ row ∈ rows, ∀ g ∈ row.ranges, Apart (b, 24 * cap) g) ∧
      (∀ k, ∀ lt : k < rows.length, ∀ k', ∀ lt' : k' < rows.length, k ≠ k' →
        ∀ x ∈ rows[k].ranges, ∀ y ∈ rows[k'].ranges, Apart x y) ∧
      (∀ row ∈ rows, ∀ c ∈ row.coins, ∀ g ∈ coinBlock c.2 c.1,
        Apart (row.data, 48 * row.cap) g) ∧
      (∀ row ∈ rows, ∀ j, ∀ lt : j < row.coins.length, ∀ j', ∀ lt' : j' < row.coins.length,
        j ≠ j' → ∀ x ∈ coinBlock row.coins[j].2 row.coins[j].1,
          ∀ y ∈ coinBlock row.coins[j'].2 row.coins[j'].1, Apart x y) := by
  obtain ⟨head, tail⟩ := List.pairwise_cons.mp h.gaps
  obtain ⟨within, across⟩ := List.pairwise_flatMap.mp tail
  refine ⟨fun row mem g inside => head g (List.mem_flatMap.mpr ⟨row, mem, inside⟩),
    fun k lt k' lt' ne x one y two => ?_, fun row mem c found g inside => ?_,
    fun row mem j lt j' lt' ne x one y two => ?_⟩
  · have at_ := List.pairwise_iff_getElem.mp across
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact at_ k k' lt lt' less x one y two
    · exact (at_ k' k lt' lt more y two x one).symm
  · exact (List.pairwise_cons.mp (within row mem)).1 g (List.mem_flatMap.mpr ⟨c, found, inside⟩)
  · have blocks := (List.pairwise_flatMap.mp (List.pairwise_cons.mp (within row mem)).2).2
    have at_ := List.pairwise_iff_getElem.mp blocks
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact at_ j j' lt lt' less x one y two
    · exact (at_ j' j lt' lt more y two x one).symm

end BtcLean.Impl.ISA.X86.Chain
