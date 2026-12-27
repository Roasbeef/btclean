import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Active.EntryVector
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
  # The growth of the active chain in Core on RV64

  Checked claims:
  * `leads_chainGrow`: `_M_default_append` adds null pointers to the end of a vector of pointers. It
    moves the vector to a new block if the old block is too short.
  * `entries_pred`, `entries_eight`, `entries_two`, `entries_zero`: numbers of entries as words.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell c a : Word} {cap n : Nat}
  {xs : List Word} {m heap : Memory} {r u : Nat → Word}

/-- The size of the new block, if the function needs one. -/
def grownSize (xs : List Word) (n : Nat) : Nat := 8 * (xs.length + max xs.length n)

/-- The vector has `n` more entries, which are null. The function may have moved it. -/
def ChainGrown (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap : Nat) (xs : List Word)
    (n : Nat) (S : List (Word × Nat)) (m fin : Memory) : Prop :=
  ∃ b room, EntryVector p H c b room (xs ++ List.replicate n 0#64) fin ∧
    (b = a ∧ room = cap ∨ Unused H m (b, 8 * room)) ∧
      Since H [(a, 8 * cap)] S (units (grownSize xs n)) m fin

/-- The saved registers. -/
private def GrowSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ Linked p CoreActiveRV64.image heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 88#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem GrowSaved.copied (saved : GrowSaved p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 88#64) (r 2 - 88#64) 88) : GrowSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers of the function. -/
private def GrowRegs (cell c : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 96#64 ∧ u 9 = c ∧ u 18 = cell ∧ Keeps [3, 4, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem grow_exit {S : List (Word × Nat)} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (saved : GrowSaved p lib cell r heap) (regs : GrowRegs cell c r u)
    (grown : ChainGrown p H c a cap xs n S m heap) :
    Leads p lib ⟨coreRV64ChainGrowBase + 164#64, u, heap⟩
      (Handed H ⟨coreRV64ChainGrowBase, r, m⟩ ((a, 8 * cap) :: S) fun _ fin =>
        ChainGrown p H c a cap xs n S m fin) := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u9, u18, kept⟩ := regs
  have code' := code .chainGrow
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) grown.choose_spec.choose_spec.2.2.keeps
    grown

/-- The number of entries between two pointers. -/
theorem entries_between {i j : Nat} (le : i ≤ j) (small : j < 2 ^ 60) :
    BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * j) - (a + BitVec.ofNat 64 (8 * i))) 3 =
      BitVec.ofNat 64 (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have low : BitVec.ofNat 64 k < 1152921504606846976#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [Nat.add_sub_cancel_left, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul (x := 8) (y := k)]
  generalize BitVec.ofNat 64 k = w at *
  generalize BitVec.ofNat 64 (8 * i) = v
  bv_decide

/-- One less. -/
theorem entries_pred :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- Eight times a number. -/
theorem entries_eight : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w
  bv_decide

/-- The size of the array without its first new entry. -/
private theorem rest_size {v w : Word} : v <<< 3 + (a + (w + 8#64)) - (a + w) +
    18446744073709551608#64 = BitVec.ofNat 64 8 * v := by bv_decide

/-- Twice a number. -/
theorem entries_two : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w
  bv_decide

/-- A small number is zero as a word only if it is zero. -/
theorem entries_zero (small : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  refine ⟨fun is => ?_, fun is => by rw [is]⟩
  have := congrArg BitVec.toNat is
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this

/-- What the caller provides. -/
private def GrowSite (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap n : Nat)
    (xs : List Word) (r : Nat → Word) (m : Memory) : Prop :=
  (r 1).toNat % 2 = 0 ∧ Owned p.readable p.writable 16 (r 2 - 4192#64, 4192) ∧
    H.Owned m (r 2 - 4192#64) 4192 ∧ EntryVector p H c a cap xs m ∧
    Apart (r 2 - 4192#64, 4192) (c, 24) ∧ Apart (r 2 - 4192#64, 4192) (a, 8 * cap) ∧
    grownSize xs (n + 1) ≤ largeLimit

/-- The goal of the function. -/
private abbrev GrowDone (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap n : Nat)
    (xs : List Word) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64ChainGrowBase, r, m⟩ ((a, 8 * cap) :: [(c, 24), (r 2 - 4192#64, 4192)])
    fun _ fin => ChainGrown p H c a cap xs (n + 1) [(c, 24), (r 2 - 4192#64, 4192)] m fin

set_option maxRecDepth 65536 in
/-- The new entries are null. The function stores the new end of the vector and returns. -/
private theorem grow_filled {fin : Memory} (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap) (saved : GrowSaved p lib cell r heap)
    (space : xs.length + (n + 1) ≤ cap) (regs : GrowRegs cell c r u)
    (u15 : u 15 = a + BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
    (stores : Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
      (r 2 - 4192#64, 4096)] heap fin) (same : Frozen p heap fin)
    (zeros : Zeros fin (a + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1))) :
    Leads p lib ⟨coreRV64ChainGrowBase + 236#64, u, fin⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := site
  have limit := vector.small
  unfold largeLimit at limit
  have object := vector.object
  replace saved := saved.copied same (changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(two.symm.mono (part_slice (by omega))).mono_right (by region), by region⟩))
  obtain ⟨u2, u9, u18, kept⟩ := regs
  have ⟨host, code, _⟩ := id saved
  have code' := code .chainGrow
  rv_run code' 164
  refine leads_pause (known := fun e => Changes [(c + 8#64, 8)] fin e ∧
    readLE e (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
    ⟨by region, by rv_fact⟩ ?_
  rintro e ⟨last, value⟩
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4192#64, 4192) := .head (by decide)
  have block : Part (a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) (a, 8 * cap) :=
    part_slice (by omega)
  have field : Part (c + 8#64, 8) (c, 24) := by region
  replace saved := saved.copied (changes_frozen last (by simpa using by region))
    (changes_copy last (List.forall_mem_singleton.mpr
      ((one.symm.mono field).mono_right (by region))))
  replace zeros : Zeros e (a + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)) := fun i lt =>
    (changes_copy last (List.forall_mem_singleton.mpr
      ((vector.gap.mono field).mono_right block)) i lt).trans (zeros i lt)
  have used := first.owned stackTaken
  obtain ⟨vector, step⟩ := (vector.past first (List.forall_mem_singleton.mpr one)
    (List.forall_mem_singleton.mpr two) (by simp)).extended (T := (r 2 - 4192#64, 4192)) space
      ((stores.parts (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.tail _ (.head _)), low⟩⟩)).trans (last.parts
          (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))) one two used zeros value
  exact grow_exit link stack saved ⟨u2, u9, u18, kept⟩ ⟨a, cap, vector, .inl ⟨rfl, rfl⟩,
    Since.loose (gone := [(a, 8 * cap)]) (((first.parts (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩)).trans step (by simp) fun q mem =>
        .inl ⟨q, mem, .refl⟩).less (Nat.zero_le _))⟩

set_option maxRecDepth 65536 in
/-- The old block has room for the new entries. -/
private theorem grow_there (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap) (saved : GrowSaved p lib cell r heap)
    (space : xs.length + (n + 1) ≤ cap) (regs : GrowRegs cell c r u)
    (u8 : u 8 = BitVec.ofNat 64 (n + 1)) (u14 : u 14 = a + BitVec.ofNat 64 (8 * xs.length)) :
    Leads p lib ⟨coreRV64ChainGrowBase + 198#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := id site
  have limit := vector.small
  unfold largeLimit at limit
  have place := vector.cell (i := xs.length) (by omega)
  have ⟨host, code, _⟩ := id saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u2, u9, u18, kept⟩ := id regs
  have code' := code .chainGrow
  have start : Later p heap heap := .refl
  rv_run code' 236
  rw [entries_pred]
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left rfl]
    exact grow_filled site first saved space ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) (by region) (by assumption) (zeros_front (by rv_fact; rfl) fun _ lt =>
        absurd lt (Nat.not_lt_zero _))
  · rw [ite_eq_right fun is => single ((entries_zero (by omega)).mp is)]
    have next : a + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
        a + BitVec.ofNat 64 (8 * xs.length + 8) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    have tail : Owned p.readable p.writable 1
        (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact owned_slice vector.own (by omega)
    have inside : Part (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n)
        (a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) :=
      part_slice (o := 8) (by omega)
    have off : Apart (r 2 - 96#64 - 4096#64, 4096)
        (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact (two.mono (by region)).mono_right (part_slice (by omega))
    rv_run code'
    have size : BitVec.ofNat 64 n <<< 3 + (a + (BitVec.ofNat 64 (8 * xs.length) + 8#64)) -
        (a + BitVec.ofNat 64 (8 * xs.length)) + 18446744073709551608#64 =
          BitVec.ofNat 64 (8 * n) := by
      rw [BitVec.ofNat_mul (x := 8) (y := n)]
      exact rest_size
    rw [size, ← BitVec.add_assoc a]
    refine leads_pause (known := fun e =>
      Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8)] heap e ∧
      readLE e (a + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64 ∧ Later p heap e ∧
      Linked p CoreActiveRV64.image e) ⟨by region, by rv_fact; rfl, by assumption, by assumption⟩ ?_
    rintro mid ⟨stores, null, start, code⟩
    rv_call (leads_clear (n := 8 * n) (be := 1) bytes (small := by omega)) with q out changes answer
    have code' := code .chainGrow
    obtain ⟨q10, zeros⟩ := answer
    rv_run code' 236
    refine grow_filled site first saved space ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      ?_ ?_ (by assumption) (zeros_front ?_ zeros)
    · refine Eq.trans (by rv_fact) (congrArg (a + ·) (?_ : BitVec.ofNat 64 (8 * xs.length) +
        (8#64 + BitVec.ofNat 64 (8 * n)) = _))
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)).trans
        (changes.parts ?_)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, inside⟩, ⟨_, .tail _ (.head _), by region⟩⟩
    · have copy : Copy mid out (a + BitVec.ofNat 64 (8 * xs.length))
          (a + BitVec.ofNat 64 (8 * xs.length)) 8 := changes_copy changes (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, (two.mono (by region)).mono_right (part_slice (by omega))⟩
        rw [next]
        exact slice_apart (by omega) (by omega))
      exact (read_copied copy).trans null

/-- The function holds a new block of `k` bytes at `b`. The memory was `m` at the start. -/
private def NewBlock (p : Permissions) (H : Heap (Data p)) (b : Word) (k : Nat) (m heap : Memory) :
    Prop :=
  Owned p.readable p.writable 16 (b, k) ∧ b ≠ 0#64 ∧ Unused H m (b, k) ∧ H.block heap b k

set_option maxRecDepth 65536 in
/-- The new block has all entries, and the old one is returned. -/
private theorem grow_renewed {b : Word} (site : GrowSite p H c a cap n xs r m)
    (since : Since H [(a, 8 * cap)] [(r 2 - 4192#64, 4192)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p lib cell r heap) (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (entries : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap) (regs : GrowRegs cell c r u)
    (u19 : u 19 = b) (u21 : u 21 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
    (u22 : u 22 = BitVec.ofNat 64 (xs.length + (n + 1))) :
    Leads p lib ⟨coreRV64ChainGrowBase + 148#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := site
  have object := vector.object
  have taken := vector.taken
  obtain ⟨own, nonzero, fresh, live⟩ := block
  obtain ⟨u2, u9, u18, kept⟩ := regs
  have ⟨host, code, _⟩ := id saved
  have code' := code .chainGrow
  rv_run code' 164
  rw [entries_eight, BitVec.add_comm _ b]
  have wide : Changes [(c, 24)] heap (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap c b) (c + 8#64) (b + BitVec.ofNat 64 (8 * (xs.length + (n + 1)))))
        (c + 16#64) (b + BitVec.ofNat 64 (grownSize xs (n + 1)))) := by region
  refine leads_pause (known := fun e => Changes [(c, 24)] heap e ∧ readLE e c 8 = b ∧
    readLE e (c + 8#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + (n + 1))) ∧
    readLE e (c + 16#64) 8 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
    ⟨wide, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro e ⟨stores, first, last, edge⟩
  replace saved := saved.copied (changes_frozen stores (by simpa using object.write))
    (changes_copy stores (List.forall_mem_singleton.mpr (one.symm.mono_right (by region))))
  have here : H.Owned heap c 24 := fun i lt => since.used _ (taken i lt)
    (List.forall_mem_singleton.mpr (vector.gap.symm.reads i lt))
  have step : Since H [] [(c, 24)] 0 heap e :=
    .changes stores (List.forall_mem_singleton.mpr here)
  have gap := fresh.apart taken
  have total := ((since.parts (T := [(c, 24), (r 2 - 4192#64, 4192)]) (List.forall_mem_singleton.mpr
    ⟨_, .tail _ (.head _), .refl⟩)).after step (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, .refl⟩)))
  refine grow_exit link stack saved ⟨u2, u9, u18, by rv_keeps⟩ ⟨b,
    xs.length + max xs.length (n + 1), ⟨object, step.owned here, first, ?_, edge, ?_, small,
      ⟨⟨?_, own.read⟩, own.write⟩,
      .inr ⟨by omega, nonzero, step.blocks _ _ ?_ nonzero live (by simp)⟩, gap.symm,
      entries.copied (changes_copy stores (List.forall_mem_singleton.mpr (gap.symm.mono_right
        (.head ?_))))⟩, .inr fresh, total⟩
  · rwa [List.length_append, List.length_replicate]
  · rw [List.length_append, List.length_replicate]
    omega
  · have := own.aligned
    dsimp only at this ⊢
    omega
  · omega
  · rw [List.length_append, List.length_replicate, grownSize]
    omega

set_option maxRecDepth 65536 in
/-- The function returns the old block. -/
private theorem grow_freed {b : Word} (cover : lib.Covers (heapLibrary H))
    (site : GrowSite p H c a cap n xs r m) (some : 0 < cap)
    (since : Since H [] [(r 2 - 4192#64, 4192)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p lib cell r heap) (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (entries : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap) (regs : GrowRegs cell c r u)
    (u11 : u 11 = BitVec.ofNat 64 (8 * cap)) (u19 : u 19 = b)
    (u21 : u 21 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
    (u22 : u 22 = BitVec.ofNat 64 (xs.length + (n + 1))) (u23 : u 23 = a) :
    Leads p lib ⟨coreRV64ChainGrowBase + 270#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := id site
  have limit := vector.small
  unfold largeLimit at limit
  obtain ⟨own, nonzero, fresh, live⟩ := id block
  have ⟨u2, u9, u18, kept⟩ := id regs
  have ⟨host, code, _⟩ := id saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨real, old⟩ : a ≠ 0#64 ∧ H.block m a (8 * cap) := by
    rcases vector.live with ⟨none, _⟩ | ⟨_, real, old⟩
    · exact absurd none some.ne'
    · exact ⟨real, old⟩
  have old' : H.block heap a (8 * cap) := since.blocks _ _ (by omega) real old (by simp)
  have code' := code .chainGrow
  rv_run code'
  rv_heap (leads_delete (n := 8 * cap) cover (small := by omega)) with q out same kept' release
  have low : Part (r 2 - 96#64 - 4096#64, 4096) (r 2 - 4192#64, 4192) := by region
  have used := Heap.block_owned (H := H) (m := m) old
  have gap := fresh.apart used
  have other : b ≠ a := apart_ne gap (by unfold grownSize; omega) (by omega)
  have code' := code .chainGrow
  rv_run code' 148
  refine grow_renewed site (since.before (.release release) (List.forall_mem_singleton.mpr
    ⟨_, .head _, low⟩)) (saved.copied same (keeps_copy kept'
      (taken_part (since.owned stackTaken) (by region)) ?_)) ⟨own, nonzero, fresh,
        release.blocks _ _ live other⟩ (entries.copied (keeps_copy kept'
          ((Heap.block_owned live).head _ ?_) ?_)) ⟨by rv_fact, by rv_fact, by rv_fact,
            by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨two.symm.mono_right (by region), by region⟩
  · rw [List.length_append, List.length_replicate, grownSize]
    omega
  · have head : Part (b, 8 * (xs ++ List.replicate (n + 1) 0#64).length)
        (b, grownSize xs (n + 1)) := .head (by
      rw [List.length_append, List.length_replicate, grownSize]
      omega)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨gap.symm.mono_right head, ((fresh.apart stackTaken).symm.mono low).mono_right head⟩

set_option maxRecDepth 65536 in
/-- The function copies the old entries and returns the old block. -/
private theorem grow_copied {b : Word} (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (site : GrowSite p H c a cap n xs r m)
    (since : Since H [] [(r 2 - 4192#64, 4192)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p lib cell r heap) (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (zeros : Zeros heap (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)))
    (regs : GrowRegs cell c r u)
    (u19 : u 19 = b) (u20 : u 20 = BitVec.ofNat 64 (8 * xs.length))
    (u21 : u 21 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
    (u22 : u 22 = BitVec.ofNat 64 (xs.length + (n + 1))) (u23 : u 23 = a) :
    Leads p lib ⟨coreRV64ChainGrowBase + 140#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := id site
  obtain ⟨own, nonzero, fresh, live⟩ := id block
  have ⟨u2, u9, u18, kept⟩ := id regs
  have ⟨host, code, _⟩ := id saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .chainGrow
  have edge := (vector.past since (List.forall_mem_singleton.mpr one)
    (List.forall_mem_singleton.mpr two) (by simp)).edge
  have object := vector.object
  have fit := vector.fit
  have small' : xs.length < 2 ^ 60 := by
    unfold grownSize largeLimit at small
    omega
  rv_run code' 144 250
  by_cases some : xs.length = 0
  · rw [ite_eq_left (by rw [some])]
    have old : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap := by
      refine entries_grown vector.items (fun i lt => ?_) zeros
      rw [some] at lt
      exact absurd lt (Nat.not_lt_zero i)
    rv_run code' 148 294
    rcases vector.live with ⟨none, is⟩ | ⟨some, real, _⟩
    · rw [ite_eq_left is]
      subst none
      exact grow_renewed site (Since.loose (gone := [(a, 8 * 0)]) (since.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))) saved block old regs u19 u21
        u22
    · rw [ite_eq_right real]
      rv_run code' 270
      rw [add_sub_cancel_word]
      exact grow_freed cover site some since saved block old ⟨by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
  · rw [ite_eq_right fun is => some (by
      have := (entries_zero (by omega)).mp is
      omega)]
    have sized : 8 * xs.length ≤ 8 * cap := by omega
    have wide : 8 * xs.length ≤ grownSize xs (n + 1) := by
      unfold grownSize
      omega
    have source : Shown p.readable 8 (a, 8 * xs.length) := vector.chain.array
    have target : Owned p.readable p.writable 16 (b, 8 * xs.length) := owned_front own wide
    have low : Part (r 2 - 96#64 - 4096#64, 4096) (r 2 - 4192#64, 4192) := by region
    have offStack := (fresh.apart stackTaken).symm
    have one' : Apart (r 2 - 96#64 - 4096#64, 4096) (a, 8 * xs.length) :=
      (two.mono low).mono_right (.head sized)
    have two' : Apart (r 2 - 96#64 - 4096#64, 4096) (b, 8 * xs.length) :=
      (offStack.mono low).mono_right (.head wide)
    have items := (vector.past since (List.forall_mem_singleton.mpr one)
      (List.forall_mem_singleton.mpr two) (by simp)).items
    have start : Later p heap heap := .refl
    rv_run code'
    rv_call (leads_move (n := 8 * xs.length) moves (small := by omega)) with q out changes answer
    obtain ⟨q10, copied⟩ := answer
    have writes : Since H [] [(b, 8 * xs.length), (r 2 - 96#64 - 4096#64, 4096)] 0 heap out := by
      refine .changes changes ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨taken_part (Heap.block_owned live) (.head wide),
        taken_part (since.owned stackTaken) low⟩
    replace since := since.trans writes (by simp) (T := _) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr fun x hit => fresh x ((Part.head wide) x hit), .inl ⟨_, .head _, low⟩⟩)
    replace saved := saved.copied (heap := out) (by assumption) (changes_copy changes (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(offStack.symm.mono (.head wide)).mono_right (by region), by region⟩))
    have wrap := own.read.1
    have rest : Zeros out (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)) := fun i lt =>
      (changes_copy changes (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, (offStack.mono low).mono_right (part_slice (by unfold grownSize; omega))⟩
        have := slice_apart (a := b) (o := 0) (k := 8 * xs.length) (q := 8 * xs.length)
          (j := 8 * (n + 1)) (by omega) (by unfold grownSize largeLimit at small; omega)
        rw [BitVec.add_zero] at this
        exact this.symm) i lt).trans (zeros i lt)
    replace items : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) out :=
      entries_grown items copied rest
    replace live := writes.blocks _ _ (by omega) nonzero live (by simp)
    have ⟨host, code, _⟩ := id saved
    have edge := (vector.past since (List.forall_mem_singleton.mpr one)
      (List.forall_mem_singleton.mpr two) (by simp)).edge
    have code' := code .chainGrow
    rv_run code' 270
    rw [add_sub_cancel_word]
    exact grow_freed cover site (by omega) since saved ⟨own, nonzero, fresh, live⟩ items
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The function requests the new block and clears the new entries. -/
private theorem grow_new (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap) (saved : GrowSaved p lib cell r heap)
    (room : ∃ k, H.room m (k + units (grownSize xs (n + 1)))) (regs : GrowRegs cell c r u)
    (u8 : u 8 = BitVec.ofNat 64 (n + 1)) (u20 : u 20 = BitVec.ofNat 64 (8 * xs.length))
    (u21 : u 21 = BitVec.ofNat 64 (grownSize xs (n + 1)))
    (u22 : u 22 = BitVec.ofNat 64 (xs.length + (n + 1))) (u23 : u 23 = a) :
    Leads p lib ⟨coreRV64ChainGrowBase + 100#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  obtain ⟨link, stack, stackTaken, vector, one, two, small⟩ := id site
  have ⟨u2, u9, u18, kept⟩ := id regs
  have ⟨host, code, _⟩ := id saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .chainGrow
  have part : Part (r 2 - 96#64 - 4096#64, 4096) (r 2 - 4192#64, 4192) := by region
  have taken : H.Owned heap (r 2 - 96#64 - 4096#64) 4096 :=
    taken_part (first.owned stackTaken) part
  rv_run code'
  rv_heap (leads_new (n := grownSize xs (n + 1)) cover (some := by unfold grownSize; omega)
    (room := room.imp fun _ all => first.room _ all)) with q out same kept grant
  obtain ⟨b, q10⟩ : ∃ b, q 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  have size : 8 * xs.length + 8 * (n + 1) ≤ grownSize xs (n + 1) := by
    unfold grownSize
    omega
  have own := granted_own grant
  have wrap := grant.fits
  have step := first.trans (.grant grant) (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, part⟩))
  rw [Nat.zero_add] at step
  have fresh : Unused H m (b, grownSize xs (n + 1)) := (unused_grant grant).since first
  replace saved := saved.copied same (keeps_copy kept (taken_part (first.owned stackTaken)
    (by region)) (List.forall_mem_singleton.mpr (by region)))
  have ⟨host, code, _⟩ := id saved
  have code' := code .chainGrow
  have start : Later p out out := .refl
  have place : Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (8 * xs.length), 8) :=
    ⟨⟨by
      have := own.aligned
      dsimp only at this ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, own.read.field _ 8 (by omega)⟩, own.write.field _ 8 (by omega)⟩
  rv_run code' 140
  rw [entries_pred, BitVec.add_comm _ b]
  have fill (v : Nat → Word) (fin : Memory) (regs : GrowRegs cell c r v) (v19 : v 19 = b)
      (v20 : v 20 = BitVec.ofNat 64 (8 * xs.length))
      (v21 : v 21 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
      (v22 : v 22 = BitVec.ofNat 64 (xs.length + (n + 1))) (v23 : v 23 = a)
      (stores : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
        (r 2 - 4192#64, 4096)] out fin) (same : Frozen p out fin)
      (zeros : Zeros fin (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1))) :
      Leads p lib ⟨coreRV64ChainGrowBase + 140#64, v, fin⟩ (GrowDone p H c a cap n xs r m) := by
    have inside : Part (b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1))
        (b, grownSize xs (n + 1)) := part_slice size
    have low : Part (r 2 - 4192#64, 4096) (r 2 - 4192#64, 4192) := .head (by decide)
    have apart := fresh.apart stackTaken
    have more : Since H [] [(b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
        (r 2 - 4192#64, 4096)] 0 out fin := by
      refine .changes stores ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨taken_part (Heap.block_owned grant.live) inside,
        taken_part (step.owned stackTaken) low⟩
    refine grow_copied cover moves site (step.trans more (by simp) ?_) (saved.copied same
      (changes_copy stores ?_)) ⟨own, grant.nonzero, fresh, more.blocks _ _ (by omega)
        grant.nonzero grant.live (by simp)⟩ zeros regs v19 v20 v21 v22 v23 <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨.inr fun x hit => fresh x (inside x hit), .inl ⟨_, .head _, low⟩⟩
    · exact ⟨(apart.mono inside).mono_right (by region), by region⟩
  refine leads_pause (known := fun e => Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8)] out e ∧
    readLE e (b + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64 ∧ Later p out e ∧
    Linked p CoreActiveRV64.image e) ⟨by region, by rv_fact; rfl, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, zero, start, code⟩
  have code' := code .chainGrow
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left rfl]
    exact fill _ _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (stores.parts (List.forall_mem_singleton.mpr
        ⟨_, .head _, .refl⟩)) start (zeros_front zero fun _ lt => absurd lt (Nat.not_lt_zero _))
  · rw [ite_eq_right fun is => single ((entries_zero (by omega)).mp is)]
    have next : b + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
        b + BitVec.ofNat 64 (8 * xs.length + 8) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    have tail : Owned p.readable p.writable 1
        (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact owned_slice own (by omega)
    have inside : Part (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n)
        (b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) :=
      part_slice (o := 8) (by omega)
    have off : Apart (r 2 - 96#64 - 4096#64, 4096)
        (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact ((fresh.apart stackTaken).symm.mono part).mono_right (part_slice (by omega))
    rv_run code'
    rw [entries_eight, ← BitVec.add_assoc b]
    rv_call (leads_clear (n := 8 * n) (be := 1) bytes (small := by omega)) with v fin changes answer
    obtain ⟨v10, zeros⟩ := answer
    refine fill _ _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) ?_ (by assumption) (zeros_front ?_ zeros)
    · refine (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)).trans
        (changes.parts ?_)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, inside⟩, ⟨_, .tail _ (.head _), by region⟩⟩
    · have copy : Copy mid fin (b + BitVec.ofNat 64 (8 * xs.length))
          (b + BitVec.ofNat 64 (8 * xs.length)) 8 := changes_copy changes (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ((fresh.apart stackTaken).symm.mono part).mono_right (part_slice (by omega))⟩
        rw [next]
        exact slice_apart (by omega) (by omega))
      exact (read_copied copy).trans zero

set_option maxRecDepth 65536 in
/-- The function moves the entries to a new block. -/
private theorem grow_moved (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap) (saved : GrowSaved p lib cell r heap)
    (room : ∃ k, H.room m (k + units (grownSize xs (n + 1)))) (regs : GrowRegs cell c r u)
    (u8 : u 8 = BitVec.ofNat 64 (n + 1)) (u11 : u 11 = BitVec.ofNat 64 (2 ^ 60 - 1 - xs.length))
    (u12 : u 12 = BitVec.ofNat 64 xs.length) (u13 : u 13 = BitVec.ofNat 64 (2 ^ 60 - 1))
    (u20 : u 20 = BitVec.ofNat 64 (8 * xs.length)) (u23 : u 23 = a) :
    Leads p lib ⟨coreRV64ChainGrowBase + 74#64, u, heap⟩ (GrowDone p H c a cap n xs r m) := by
  have ⟨link, stack, stackTaken, vector, one, two, small⟩ := id site
  unfold grownSize largeLimit at small
  have ⟨u2, u9, u18, kept⟩ := id regs
  have ⟨host, code, _⟩ := id saved
  have code' := code .chainGrow
  have value {k : Nat} (less : k < 2 ^ 60) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_run code' 78 310
  rw [value (by omega), value (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  have sum : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 xs.length =
      BitVec.ofNat 64 (xs.length + (n + 1)) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  rv_run code' 86 240
  rw [value (by omega), value (by omega)]
  refine leads_branch (fun more => ?_) fun less => ?_
  · rv_run code' 246 288
    rw [sum, value (by omega), value (by omega)]
    refine leads_branch (fun no => by omega) fun _ => ?_
    rv_run code' 100
    rw [entries_eight]
    exact grow_new cover moves site first saved room
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (Eq.trans (by rv_fact : _ = BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
        (by rw [grownSize, Nat.max_eq_right (by omega)]))
      (by rv_fact) (by rv_fact)
  · rv_run code' 100 282
    rw [entries_two, sum, value (by omega), value (by omega)]
    refine leads_branch (fun _ => ?_) fun no => by omega
    rv_run code' 246 288
    rw [value (by omega), value (by omega)]
    refine leads_branch (fun _ => ?_) fun no => by omega
    rv_run code' 100
    rw [entries_eight]
    exact grow_new cover moves site first saved room
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (Eq.trans (by rv_fact : _ = BitVec.ofNat 64 (8 * (2 * xs.length)))
        (by rw [grownSize, Nat.max_eq_left (by omega), Nat.two_mul]))
      (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- `_M_default_append` adds A1 null pointers to the vector at A0. -/
theorem leads_chainGrow (host : Host p lib cell m) (code : Linked p CoreActiveRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (moves : lib.Covers (moveLibrary p))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (vector : EntryVector p H c a cap xs m)
    (one : Apart (r 2 - 4192#64, 4192) (c, 24)) (two : Apart (r 2 - 4192#64, 4192) (a, 8 * cap))
    (some : 0 < n) (small : grownSize xs n ≤ largeLimit)
    (room : ∃ k, H.room m (k + units (grownSize xs n))) (r10 : r 10 = c)
    (r11 : r 11 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreRV64ChainGrowBase, r, m⟩
      (Handed H ⟨coreRV64ChainGrowBase, r, m⟩
        ((a, 8 * cap) :: [(c, 24), (r 2 - 4192#64, 4192)]) fun _ fin =>
        ChainGrown p H c a cap xs n [(c, 24), (r 2 - 4192#64, 4192)] m fin) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr some
  have site : GrowSite p H c a cap n xs r m := ⟨link, stack, stackTaken, vector, one, two, small⟩
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨object, _, first, last, edge, fit, limit, own, live, gap, items⟩ := vector
  unfold grownSize at small
  unfold largeLimit at small limit
  have code' := code .chainGrow
  rv_run code' 36
  refine leads_pause (known := fun e => Changes [(r 2 - 96#64, 96)] m e ∧ GrowSaved p lib cell r e)
    ⟨by region, by assumption, by assumption, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, saved⟩
  have part : Part (r 2 - 96#64, 96) (r 2 - 4192#64, 4192) := by region
  have step : Since H [] [(r 2 - 4192#64, 4192)] 0 m mid :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))
      (List.forall_mem_singleton.mpr stackTaken)
  replace vector := vector.past step (List.forall_mem_singleton.mpr one)
    (List.forall_mem_singleton.mpr two) (by simp)
  have ⟨host, code, _⟩ := id saved
  have ⟨_, _, first, last, edge, _, _, _, _, _, _⟩ := id vector
  have code' := code .chainGrow
  have none : BitVec.ofNat 64 (n + 1) ≠ 0#64 := fun is =>
    absurd ((entries_zero (by omega)).mp is) (Nat.succ_ne_zero n)
  rv_run code' 70
  rw [ite_eq_right none]
  rv_run code' 70
  rv_run code' 74 198
  have size : BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * xs.length) - a) 3 =
      BitVec.ofNat 64 xs.length := by
    have := entries_between (a := a) (Nat.zero_le xs.length) (by omega)
    rwa [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at this
  rw [entries_between fit (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), size]
  refine leads_branch (fun space => ?_) fun full => ?_
  · exact grow_there site step saved (by omega) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) (by rv_fact)
  · refine grow_moved cover moves site step saved room
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) ?_ (by rv_fact) (by rv_fact; rfl) ?_ (by rv_fact)
    · refine Eq.trans (by rv_fact; rfl : _ = 1152921504606846975#64 - BitVec.ofNat 64 xs.length) ?_
      rw [show 1152921504606846975#64 = BitVec.ofNat 64 (2 ^ 60 - 1 - xs.length + xs.length) by
        rw [Nat.sub_add_cancel (by omega)]; rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · exact Eq.trans (by rv_fact : _ = a + BitVec.ofNat 64 (8 * xs.length) - a)
        (add_sub_cancel_word _ _)

end BtcLean.Impl.ISA.RV64.Chain
