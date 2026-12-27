import BtcLean.Impl.ISA.RV64.Chain.MerkleScan

/-!
  # One level of Core's merkle computation on RV64

  A round repeats the last hash of an odd level and then hashes the pairs in
  place. The repeated hash can need a larger block.

  Checked claims:
  * `leads_pad`: the level has an even number of hashes behind this part, and
    the next level is the same.
  * `leads_pairs`: the vector then holds the next level.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {xs : List Hash256} {f : Bool}

/-- The vector holds an even level with the same next level as `xs`. -/
structure Padded (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The level. -/
  level : ∃ c size ys, Level p H v b n cap r m c size ys heap ∧ RootRegs cell v c f r u ∧
    u 15 = c + BitVec.ofNat 64 (32 * ys.length) ∧ ys.length % 2 = 0 ∧ xs.length ≤ ys.length ∧
    ys.length ≤ xs.length + 1 ∧ foldLevel ys = foldLevel xs

/-- The state at the start of a round. -/
structure LevelRound (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The level. -/
  level : ∃ c size, Level p H v b n cap r m c size xs heap ∧ RootRegs cell v c f r u ∧
    u 9 = BitVec.ofNat 64 xs.length ∧ u 26 = c + BitVec.ofNat 64 (32 * xs.length)

/-- The last hash of a row. -/
theorem last_hash {k : Nat} (some : 0 < k) : BitVec.ofNat 64 (32 * k) + 18446744073709551584#64 =
    BitVec.ofNat 64 (32 * (k - 1)) := by
  rw [show 32 * k = 32 * (k - 1) + 32 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  simp

/-- A full vector meets the duties for growing it. -/
theorem Level.site {q : Nat → Word} (level : Level p H v b n cap r m c xs.length xs heap)
    (site : RootSite p H v b n cap r m) (odd : xs.length % 2 = 1) (some : 1 < xs.length)
    (link : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 112#64) (q10 : q 10 = v)
    (q11 : q 11 = c + BitVec.ofNat 64 (32 * xs.length))
    (q12 : q 12 = c + BitVec.ofNat 64 (32 * (xs.length - 1))) :
    Full p H v c xs.length xs.length q heap := by
  have top : q 2 - 4208#64 = r 2 - 4320#64 := by rw [q2, BitVec.sub_sub]; rfl
  have offStack := (level.apart site.stackTaken site.two.symm).symm
  have offVector := (level.apart site.vectorTaken site.three.symm).symm
  have part : Part (c + BitVec.ofNat 64 (32 * (xs.length - 1)), 32) (c, 32 * xs.length) :=
    part_slice (by omega)
  obtain ⟨⟨first, last, full, own, wrap, live, fit, row⟩, from_, stackIn, vectorIn, keeps, blocks,
    rooms, spare, short, _⟩ := level
  obtain ⟨nonzero, live⟩ := live (by omega)
  have small : 64 * xs.length ≤ largeLimit := by
    obtain less | old := spare odd
    · omega
    · exact old.1 ▸ site.small
  have taken : H.Owned heap c (32 * xs.length) := Heap.block_owned live
  obtain ⟨_, stack, vector, _, _, _, _, _, one, _⟩ := site
  constructor
  all_goals first
    | assumption
    | (rw [top]; first
      | region
      | exact one.mono (.head (by decide))
      | exact offStack.mono (.head (by decide))
      | exact taken_part stackIn (.head (by decide))
      | (rw [q12]; exact (offStack.mono (.head (by decide))).mono_right part))
    | (rw [q12]; first
      | exact shown_slice own.toShown (by omega)
      | exact taken_part taken part)
    | omega

/-- A vector with place for one more hash gets its last hash twice. -/
theorem Level.append {mid out : Memory} (level : Level p H v b n cap r m c size xs heap)
    (site : RootSite p H v b n cap r m) (odd : xs.length % 2 = 1) (place : xs.length < size)
    (copied : Changes [(c + BitVec.ofNat 64 (32 * xs.length), 32), (r 2 - 4208#64, 4096)] heap mid)
    (same : Copy heap mid (c + BitVec.ofNat 64 (32 * xs.length))
      (c + BitVec.ofNat 64 (32 * (xs.length - 1))) 32)
    (stores : Changes [(v, 24)] mid out) (first : readLE out v 8 = c)
    (last : readLE out (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (xs.length + 1)))
    (full : readLE out (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) :
    Level p H v b n cap r m c size (xs ++ [xs[xs.length - 1]]) out := by
  have offStack := (level.apart site.stackTaken site.two.symm).symm
  have offVector := (level.apart site.vectorTaken site.three.symm).symm
  have fit := level.row.fit
  have wrap := level.row.wrap
  have short := level.short
  have part : Part (c + BitVec.ofNat 64 (32 * xs.length), 32) (c, 32 * size) :=
    part_slice (by omega)
  have part' : Part (r 2 - 4208#64, 4096) (r 2 - 4320#64, 4320) := by region
  have one : Changes [(v, 24), (c, 32 * size), (r 2 - 4320#64, 4320)] heap mid :=
    changes_parts copied (by simpa using ⟨.inr (.inl part), .inr (.inr part')⟩)
  have two : Changes [(v, 24), (c, 32 * size), (r 2 - 4320#64, 4320)] mid out :=
    changes_parts stores (by simpa using .inl Part.refl)
  have count : (xs ++ [xs[xs.length - 1]]).length = xs.length + 1 := by simp
  refine level.changes (one.trans two) first (by rw [count]; exact last) full
    (hashes_append ?_ ?_) (by omega) ?_ (by omega)
  · refine hashes_keep (hashes_keep level.row.row copied ?_) stores ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, (offStack.mono_right (.head (by omega))).mono part'⟩
      have := slice_apart (a := c) (o := 0) (k := 32 * xs.length) (q := 32 * xs.length) (j := 32)
        (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · simpa using offVector.mono_right (.head (by omega))
  · refine spells_copy (level.row.row (xs.length - 1) (by omega)) ?_
    rw [Hash256.bytes, Hash256.length_val]
    exact copy_keep same stores (by simpa using offVector.mono_right part)
  · unfold largeLimit at short ⊢
    omega

set_option maxRecDepth 65536 in
/-- An odd level gets its last hash twice. -/
theorem leads_pad (heaps : lib.Covers (heapLibrary H))
    (site : RootSite p H v b n cap r m) (room : ∃ k, H.room m (k + units (64 * n)))
    (some : 1 < xs.length) (odd : xs.length % 2 = 1) (saved : RootSaved p lib cell r heap)
    (level : Level p H v b n cap r m c size xs heap) (regs : RootRegs cell v c f r u)
    (u26 : u 26 = c + BitVec.ofNat 64 (32 * xs.length)) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 284#64, u, heap⟩
      (Reached (coreRV64ComputeMerkleRootBase + 88#64)
        (Padded p lib H cell v b n cap r m xs f)) := by
  have code := saved.code
  have code' := code .computeMerkleRoot
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs'
  have site' := site
  obtain ⟨link, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site'
  have level' := level
  obtain ⟨⟨first, last, full, own, wrap, live, fit, row⟩, from_, stackIn, vectorIn, keeps, blocks,
    rooms, spare, short, _⟩ := level'
  have offStack := (level.apart stackTaken two.symm).symm
  have offVector := (level.apart vectorTaken three.symm).symm
  have twice : foldLevel (xs ++ [xs[xs.length - 1]]) = foldLevel xs := by
    have := foldLevel_odd odd (List.ne_nil_of_length_pos (by omega))
    rwa [List.getLast_eq_getElem] at this
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · obtain rfl : size = xs.length := by
      by_contra ne
      exact offsets_ne (b := c) (show 32 * xs.length < 32 * size by omega) (by omega) yes.symm
    rv_run code'
    rw [last_hash (by omega)]
    have more : ∃ k, H.room heap (k + units (64 * xs.length)) := by
      obtain less | ⟨now, _, same⟩ := spare odd
      · omega
      · rw [now]
        exact room.imp fun k => same _
    rv_heap (leads_growHashes host code heaps (level.site site odd some
      (by simp only [↓readPut]; decide) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      more) with q out same keeps ⟨d, grown⟩
    have next := level.grow odd some (Nat.lt_irrefl _) grown keeps (by simp only [↓readPut])
      (by simp only [↓readPut]) site offStack.symm
    have frame : Copy heap out (r 2 - 112#64) (r 2 - 112#64) 112 := by
      refine keeps_copy keeps (taken_part stackIn (by region)) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region, by region⟩
    have saved := saved.copied (by assumption) (by assumption) frame
      (fixed_copy same guardFixed)
    have first' := next.row.first
    have last' := next.row.last
    have code' := saved.code .computeMerkleRoot
    rv_run code' 88
    refine .done ⟨rfl, saved, d, _, _, next, ?_, ?_, ?_, ?_, ?_, twice⟩
    · constructor <;> (try dsimp only) <;> rv_fact
    · rv_fact
    all_goals simp
    omega
  · have ne : size ≠ xs.length := fun eq => no (by rw [eq])
    rv_run code'
    rw [last_hash (by omega)]
    have src := shown_slice own.toShown (show 32 * (xs.length - 1) + 32 ≤ 32 * size by omega)
    have dst := owned_slice own (show 32 * xs.length + 32 ≤ 32 * size by omega)
    have part : Part (c + BitVec.ofNat 64 (32 * xs.length), 32) (c, 32 * size) :=
      part_slice (by omega)
    have gapStack := offStack.mono_right part
    have gapVector := offVector.mono_right part
    rv_call (leads_copy (n := 32) (al := 1) (be := 1) bytes) with q out changes ⟨_, copied⟩
    rw [scratch_word] at changes
    have saved := saved.changed changes (by assumption) (by assumption)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨gapStack.symm.mono_right (by region), by region⟩)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩)
    have object : Copy heap out v v 24 := changes_copy changes (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨gapVector.symm, by region⟩)
    have first' : readLE out v 8 = c := by rw [← first]; rv_fact
    have last' : readLE out (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * xs.length) := by
      rw [← last]
      rv_fact
    have code' := code .computeMerkleRoot
    rv_run code' 88
    have out4 : c + (BitVec.ofNat 64 (32 * xs.length) + 32#64) =
        c + BitVec.ofNat 64 (32 * (xs.length + 1)) := by rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [out4]
    refine leads_pause (known := fun fin => Changes [(v, 24)] out fin ∧ readLE fin v 8 = c ∧
      readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (xs.length + 1)) ∧
      readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size))
      ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro fin ⟨stores, first', last', full'⟩
    have same := changes_frozen (p := p) stores (by simpa using vector.write)
    have next := level.append site odd (by omega) changes copied stores first' last' full'
    have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
      (by simpa using by region) (by simpa using by region)
    refine .done ⟨rfl, saved, c, _, _, next, ?_, ?_, ?_, ?_, ?_, twice⟩
    · constructor <;> (try dsimp only) <;> rv_fact
    · simp only [List.length_append, List.length_singleton]
      rv_fact
    all_goals simp only [List.length_append, List.length_singleton]
    all_goals omega

set_option maxRecDepth 65536 in
/-- The pairs of an even level give the next level. -/
theorem leads_pairs (cover : lib.Covers (pairLibrary p)) (site : RootSite p H v b n cap r m)
    (some : 1 < xs.length) (now : Padded p lib H cell v b n cap r m xs f u heap) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 88#64, u, heap⟩ (Reached
      (if 1 < (foldLevel xs).length then coreRV64ComputeMerkleRootBase + 76#64
        else coreRV64ComputeMerkleRootBase + 158#64)
      (LevelRound p lib H cell v b n cap r m (foldLevel xs) f)) := by
  obtain ⟨saved, c, size, ys, level, regs, u15, even, low, high, next⟩ := now
  rw [← next]
  obtain ⟨k, count⟩ : ∃ k, ys.length = 2 * k := ⟨ys.length / 2, by omega⟩
  have count' : (foldLevel ys).length = k := by rw [foldLevel_length]; omega
  have pos : 0 < k := by omega
  have code := saved.code
  have code' := code .computeMerkleRoot
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs'
  have site' := site
  obtain ⟨link, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site'
  have level' := level
  obtain ⟨⟨first, last, full, own, wrap, live, fit, row⟩, from_, stackIn, vectorIn, keeps, blocks,
    rooms, spare, short, _⟩ := level'
  have offStack := (level.apart stackTaken two.symm).symm
  have offVector := (level.apart vectorTaken three.symm).symm
  have limit : 32 * ys.length < 2 ^ 63 := Nat.lt_of_le_of_lt short (by decide)
  rw [count] at u15 limit last
  rv_run code'
  rw [hash_count limit, half_word (by omega)]
  have own' : Owned p.readable p.writable 1 (c, 64 * k) := by
    have := owned_slice own (o := 0) (k := 64 * k) (by omega)
    rwa [BitVec.add_zero] at this
  have gap : Apart (r 2 - 4320#64, 4320) (c, 64 * k) := offStack.mono_right (.head (by omega))
  have wide : 64 * k < 2 ^ 64 := by omega
  have fewer : Part (c, 32 * k) (c, 32 * size) := .head (by omega)
  rv_call (leads_hashPairs (al := 1) (xs := ys) (k := k) cover) with q out changes _
  rename_i hashed
  rw [scratch_word] at changes
  have object : Copy heap out v v 24 := changes_copy changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(offVector.mono_right fewer).symm, by region⟩)
  have saved := saved.changed changes (by assumption) (by assumption)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(offStack.mono_right fewer).symm.mono_right (by region), by region⟩)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨apart_fixed guardFixed own.write fewer .refl, by region⟩)
  have code' := saved.code .computeMerkleRoot
  rv_run code'
  rw [hash_count limit, half_word (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code'
  rw [row_size (by omega)]
  refine leads_branch (fun yes => absurd yes.symm (offsets_ne (by omega) (by omega))) fun _ => ?_
  rv_run code' 76 158
  rw [row_count (by omega)]
  refine leads_pause (known := fun fin => Changes [(v, 24)] out fin ∧ readLE fin v 8 = c ∧
    readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * k) ∧
    readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size))
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, first', last', full'⟩
  have same := changes_frozen (p := p) stores (by simpa using vector.write)
  have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
    (by simpa using by region) (by simpa using by region)
  have next : Level p H v b n cap r m c size (foldLevel ys) fin := by
    have parts : Changes [(v, 24), (c, 32 * size), (r 2 - 4320#64, 4320)] heap out :=
      changes_parts changes (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inr (.inl fewer), .inr (.inr (by region))⟩)
    refine level.changes (parts.trans (changes_parts stores (by simpa using .inl Part.refl)))
      first' (by rw [count']; exact last') full' (hashes_keep hashed stores ?_) ?_ ?_ ?_
    · simpa [count'] using offVector.mono_right fewer
    · omega
    · exact (Nat.mul_le_mul_left 32 (by omega)).trans short
    · omega
  refine .done ⟨?_, saved, c, size, next, ?_, ?_, ?_⟩
  · dsimp only
    rw [toNat_small (by omega), count']
    simp only [show 32 < 32 * k ↔ 1 < k by omega]
    rfl
  · constructor <;> (try dsimp only) <;> rv_fact
  all_goals rw [count']
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
