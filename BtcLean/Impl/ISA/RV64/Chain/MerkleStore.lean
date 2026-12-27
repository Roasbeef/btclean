import BtcLean.Impl.ISA.RV64.Chain.MerkleRoot

/-!
  # The results of Core's `ComputeMerkleRoot` on RV64

  Checked claims:
  * `leads_merkleRoot`: the function stores the root and the flag of
    `computeMerkleRoot`. The vector then holds a live block or none, so that
    the caller can return it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c : Word}
  {n cap size : Nat} {m mid heap : Memory} {r u : Nat → Word} {xs : List Hash256} {f : Bool}

/-- The size of the flag: nothing for a null pointer. -/
def flagSize (a : Word) : Nat := if a = 0#64 then 0 else 1

/-- The ranges for the results and the stack. -/
abbrev resultRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 12, flagSize (r 12)), (r 10, 32), (r 2 - 4320#64, 4320)]

set_option maxRecDepth 65536 in
/-- The function stores the flag if the caller asks for it. -/
theorem leads_flag {ys : List Hash256} {post : State → Prop} (site : RootSite p H v b n cap r m)
    (saved : RootSaved p lib cell r mid) (level : Level p H v b n cap r m c size ys mid)
    (flag : r 12 ≠ 0#64 → u 20 = if (computeMerkleRoot xs).2 then 1#64 else 0#64)
    (u21 : u 21 = r 12)
    (next : ∀ heap, RootSaved p lib cell r heap → Changes [(r 12, flagSize (r 12))] mid heap →
      Hashes c ys heap →
      (r 12 ≠ 0#64 → readLE heap (r 12) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64) →
      Leads p lib ⟨coreRV64ComputeMerkleRootBase + 166#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 158#64, u, mid⟩ post := by
  have code' := saved.code .computeMerkleRoot
  rv_run code' 166
  refine leads_branch (fun null => ?_) fun place => ?_
  · exact next mid saved (fun _ _ => rfl) level.row.row fun no => absurd null no
  · obtain ⟨own, taken, one, two, three, four⟩ := site.flag.resolve_left place
    have flag := flag place
    rv_run code' 166
    refine leads_pause (known := fun heap => Changes [(r 12, 1)] mid heap ∧
      readLE heap (r 12) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64) ⟨by region, ?_⟩ ?_
    · split <;> rv_fact <;> rfl
    rintro heap ⟨stores, stored⟩
    have same := changes_frozen (p := p) stores (by simpa using own.write)
    refine next heap (saved.changed stores (saved.host.frozen same) (saved.code.frozen same) ?_ ?_)
      (by rwa [flagSize, ite_eq_right place]) (hashes_keep level.row.row stores ?_) fun _ => stored
    · simpa using (one.mono (by region)).symm
    · simpa using apart_fixed saved.host.guardFixed own.write .refl .refl
    · simpa using (level.apart taken four).symm.mono_right (.head (by have := level.row.fit; omega))

set_option maxRecDepth 65536 in
/-- The function stores the root. -/
theorem leads_root {ys : List Hash256} (site : RootSite p H v b n cap r m)
    (saved : RootSaved p lib cell r mid) (level : Level p H v b n cap r m c size ys heap)
    (few : ys.length ≤ 1) (hashes : Hashes c ys mid) (u2 : u 2 = r 2 - 112#64) (u18 : u 18 = c)
    (u22 : u 22 = r 10) (u24 : u 24 = cell) (u26 : u 26 = c + BitVec.ofNat 64 (32 * ys.length))
    (kept : Keeps [3, 4, 27] u r) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 166#64, u, mid⟩
      (Reached (coreRV64ComputeMerkleRootBase + 186#64) fun q heap =>
        RootSaved p lib cell r heap ∧ Changes [(r 10, 32), (r 2 - 4320#64, 4320)] mid heap ∧
        Spells (r 10) (computeMerkleRoot ys).1.bytes heap ∧
        q 2 = r 2 - 112#64 ∧ q 22 = r 10 ∧ q 24 = cell ∧ Keeps [3, 4, 27] q r) := by
  have code' := saved.code .computeMerkleRoot
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨link, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site
  have parts : ∀ s ∈ [(r 10, 32), (r 2 - 4208#64, 4096)],
      ∃ q ∈ [(r 10, 32), (r 2 - 4320#64, 4320)], Part s q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (by region)⟩
  have frame : ∀ q ∈ [(r 10, 32), (r 2 - 4208#64, 4096)], Apart q (r 2 - 112#64, 112) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have guards : ∀ q ∈ [(r 10, 32), (r 2 - 4208#64, 4096)], Apart q (cell, 8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have code := saved.code
  have host := saved.host
  match ys, few with
  | [], _ =>
    rw [List.length_nil, Nat.mul_zero, BitVec.add_zero] at u26
    rv_run code'
    rv_run code'
    rv_call (leads_clear (n := 32) (be := 1) bytes) with q out changes ⟨_, zeros⟩
    rw [scratch_word] at changes
    have saved := saved.changed changes (by assumption) (by assumption) frame guards
    have code' := saved.code .computeMerkleRoot
    rv_run code' 186
    refine .done ⟨rfl, saved, changes_parts changes parts, ?_, ?_, ?_, ?_, ?_⟩
    · rw [computeMerkleRoot]
      intro i lt
      have small : i < 32 := by rwa [Hash256.bytes, Hash256.length_val] at lt
      have zero : (0 : Hash256).bytes = List.replicate 32 0 := by decide
      simp only [zero, List.getElem_replicate]
      exact zeros i small
    · rv_fact
    · rv_fact
    · rv_fact
    · dsimp only
      rv_keeps
  | [x], _ =>
    rw [List.length_singleton] at u26
    rv_run code'
    refine leads_branch (fun yes => absurd yes.symm (row_ends (n := 1) (by omega) (by omega)))
      fun _ => ?_
    have fit := level.row.fit
    rw [List.length_singleton] at fit
    have head : Part (c, 32) (c, 32 * size) := .head (by omega)
    have src := shown_slice level.row.own.toShown (o := 0) (k := 32) (by omega)
    rw [BitVec.add_zero] at src
    have offStack := ((level.apart stackTaken two.symm).mono head).symm
    have offResult := ((level.apart resultTaken six).mono head).symm
    rv_run code'
    rv_call (leads_copy (n := 32) (al := 1) (be := 1) bytes) with q out changes ⟨_, copied⟩
    rw [scratch_word] at changes
    have saved := saved.changed changes (by assumption) (by assumption) frame guards
    refine .done ⟨rfl, saved, changes_parts changes parts, ?_, ?_, ?_, ?_, ?_⟩
    · rw [computeMerkleRoot]
      refine spells_copy (hashes 0 (by simp)) ?_
      rw [Hash256.bytes, Hash256.length_val, Nat.mul_zero, BitVec.add_zero]
      exact copied
    · rv_fact
    · rv_fact
    · rv_fact
    · dsimp only
      rv_keeps

/-- The ranges that the function may change. -/
abbrev rootRanges (v b : Word) (cap : Nat) (r : Nat → Word) : List (Word × Nat) :=
  [(v, 24), (b, 32 * cap), (r 12, flagSize (r 12)), (r 10, 32), (r 2 - 4320#64, 4320)]

/-- The results of `ComputeMerkleRoot`. The vector now has a block for `size`
hashes at `c`. -/
structure Rooted (p : Permissions) (H : Heap (Data p)) (v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) (xs : List Hash256) (c : Word) (size : Nat) (heap : Memory) :
    Prop where
  /-- The root. -/
  root : Spells (r 10) (computeMerkleRoot xs).1.bytes heap
  /-- The flag. -/
  flag : r 12 ≠ 0#64 → readLE heap (r 12) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64
  /-- The first field of the vector. -/
  first : readLE heap v 8 = c
  /-- The third field of the vector. -/
  full : readLE heap (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)
  /-- A vector without a block had none at the start. -/
  same : size = 0 → c = b ∧ cap = 0
  /-- The block is live. -/
  live : 0 < size → c ≠ 0#64 ∧ H.block heap c (32 * size)
  /-- The size of the block. -/
  wrap : c.toNat + 32 * size < 2 ^ 64
  /-- A byte of the block that was in use at the start belongs to the first
  block. -/
  from_ : ∀ x, Hits (c, 32 * size) x → H.taken m x → Hits (b, 32 * cap) x
  /-- Bytes outside the first block stay in use. -/
  used : ∀ x, H.taken m x → ¬Hits (b, 32 * cap) x → H.taken heap x
  /-- Other blocks are live. -/
  blocks : ∀ a k, H.block m a k → a ≠ b → H.block heap a k
  /-- The function takes at most one block of twice the size. -/
  room : ∀ k, H.room m (k + units (64 * n)) → H.room heap k

set_option maxRecDepth 65536 in
/-- The function returns. -/
theorem rootEnd {post : State → Prop} (site : RootSite p H v b n cap r m)
    (saved : RootSaved p lib cell r heap) (u2 : u 2 = r 2 - 112#64) (u22 : u 22 = r 10)
    (u24 : u 24 = cell) (kept : Keeps [3, 4, 27] u r)
    (next : ∀ q, q 10 = r 10 → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 186#64, u, heap⟩ post := by
  have code' := saved.code .computeMerkleRoot
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨link, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- A range in use that the rounds do not change stays in use. -/
theorem Level.owned {ys : List Hash256} {a : Word} {k : Nat}
    (level : Level p H v b n cap r m c size ys mid) (own : H.Owned m a k)
    (one : Apart (v, 24) (a, k)) (two : Apart (b, 32 * cap) (a, k))
    (three : Apart (r 2 - 4320#64, 4320) (a, k)) : H.Owned mid a k := fun i lt => by
  refine (level.keeps _ (own i lt) (outside_iff.mpr fun q mem hit => ?_)).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact one _ hit (hits_offset lt)
  · exact two _ hit (hits_offset lt)
  · exact three _ hit (hits_offset lt)

/-- The results leave the vector and its block alone. -/
theorem Level.stored {ys : List Hash256} (level : Level p H v b n cap r m c size ys mid)
    (site : RootSite p H v b n cap r m) (new : Changes (resultRanges r) mid heap)
    (root : Spells (r 10) (computeMerkleRoot xs).1.bytes heap)
    (flag : r 12 ≠ 0#64 → readLE heap (r 12) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64) :
    H.Keeps (rootRanges v b cap r) m heap ∧ Rooted p H v b n cap r m xs c size heap := by
  have flagOwn : H.Owned mid (r 12) (flagSize (r 12)) ∧
      Apart (r 12, flagSize (r 12)) (v, 24) := by
    by_cases null : r 12 = 0#64
    · rw [flagSize, ite_eq_left null]
      exact ⟨fun i lt => absurd lt (Nat.not_lt_zero _), fun x hit => absurd hit (Nat.not_lt_zero _)⟩
    · obtain ⟨own, taken, one, two, three, four⟩ := site.flag.resolve_left null
      rw [flagSize, ite_eq_right null]
      exact ⟨level.owned taken two four one, two.symm⟩
  have own : ∀ q ∈ resultRanges r, H.Owned mid q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨flagOwn.1, level.owned site.resultTaken site.five site.six site.four, level.stack⟩
  obtain ⟨taken, block, room⟩ := Heap.same new own
  have object : Copy mid heap v v 24 := changes_copy new (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨flagOwn.2, site.five.symm, site.one⟩)
  refine ⟨(level.keeps.mono ?_).trans ((Heap.Keeps.changes new own).mono ?_),
    root, flag, ?_, ?_, level.same, ?_, level.row.wrap, level.from_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [← level.row.first]
    rv_fact
  · rw [← level.row.full]
    rv_fact
  · rw [block]
    exact level.row.live
  · intro x own gap
    rw [taken]
    by_cases one : Hits (v, 24) x
    · exact level.vector.hit (r := (v, 24)) one
    by_cases two : Hits (r 2 - 4320#64, 4320) x
    · exact level.stack.hit (r := (r 2 - 4320#64, 4320)) two
    refine (level.keeps x own (outside_iff.mpr fun q mem => ?_)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> assumption
  · rw [block]
    exact level.blocks
  · rw [room]
    exact level.room

/-- `ComputeMerkleRoot` stores the root and the flag of the model. -/
theorem leads_merkleRoot (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : RootCover p lib H) (site : RootSite p H v b n cap r m) (row : Row p H v b cap xs m)
    (size : xs.length = n) (room : ∃ k, H.room m (k + units (64 * n))) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase, r, m⟩
      (Handed H ⟨coreRV64ComputeMerkleRootBase, r, m⟩ (rootRanges v b cap r) fun q heap =>
        q 10 = r 10 ∧ ∃ c size, Rooted p H v b n cap r m xs c size heap) := by
  have levels : Leads p lib ⟨coreRV64ComputeMerkleRootBase, r, m⟩
      (Reached (coreRV64ComputeMerkleRootBase + 158#64)
        (Bottom p lib H cell v b n cap r m xs false)) := by
    refine (rootStart host code site row size).bind ?_
    rintro ⟨_, u, heap⟩ (⟨pc, some, now⟩ | done)
    · dsimp only at pc now
      subst pc
      exact leads_levels cover site room some now
    · exact .done done
  refine levels.bind ?_
  rintro ⟨_, u, mid⟩ ⟨pc, saved, ⟨c, size, ys, level, few, u18, u26, root⟩, flag, u2, u21, u22, u24,
    kept⟩
  dsimp only at pc saved level u18 u26 flag u2 u21 u22 u24 kept
  subst pc
  refine leads_flag site saved level flag u21 fun flagged saved one hashes stored => ?_
  refine (leads_root site saved level few hashes u2 u18 u22 u24 u26 kept).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, saved, two, spelled, u2, u22, u24, kept⟩
  dsimp only at pc saved two spelled u2 u22 u24 kept
  subst pc
  refine rootEnd site saved u2 u22 u24 kept fun q q10 top kept => ?_
  rw [root] at spelled
  have flag' : r 12 ≠ 0#64 →
      readLE heap (r 12) 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64 := by
    intro asked
    obtain ⟨own, taken, first, second, third, fourth⟩ := site.flag.resolve_left asked
    have copy : Copy flagged heap (r 12) (r 12) 1 :=
      changes_copy two (by simpa using ⟨third, first⟩)
    rw [← stored asked]
    rv_fact
  have all : Changes (resultRanges r) mid heap := by
    refine (changes_parts one ?_).trans (changes_parts two ?_)
    · simpa using .inl Part.refl
    · simpa using ⟨.inr (.inl Part.refl), .inr (.inr Part.refl)⟩
  obtain ⟨keeps, done⟩ := level.stored site all spelled flag'
  exact handed_back site.link rfl top kept keeps ⟨q10, c, size, done⟩

end BtcLean.Impl.ISA.RV64.Chain
