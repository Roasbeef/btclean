import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves

/-!
  # Core's `BlockWitnessMerkleRoot` on RV64

  The function works like `BlockMerkleRoot` with the hashes that cover the
  witness data. The first leaf is zero, because the coinbase holds the
  commitment to the root.

  Checked claims:
  * `leads_witnessMerkleRoot`: the function stores the root and the flag of the
    model for these leaves.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell b c : Word} {n : Nat}
  {m mid heap : Memory} {r u : Nat → Word} {txs : List Tx}

/-- The leaves of the witness tree. -/
def witnessLeaves (txs : List Tx) : List Hash256 := 0 :: (txs.drop 1).map Tx.wtxid

/-- There is one leaf for each transaction. -/
theorem leaves_length (some : 0 < txs.length) : (witnessLeaves txs).length = txs.length := by
  rw [witnessLeaves, List.length_cons, List.length_map, List.length_drop]
  omega

/-- The memory of the function's frame. -/
structure WitnessSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem WitnessSaved.copied (h : WitnessSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 104#64) (r 2 - 104#64) 104)
    (guard : Copy mid heap cell cell 8) : WitnessSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := h
  constructor <;> rv_fact

/-- The frame survives changes elsewhere. -/
theorem WitnessSaved.changed {rs : List (Word × Nat)} (h : WitnessSaved p lib cell r mid)
    (changes : Changes rs mid heap) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap) (frame : ∀ q ∈ rs, Apart q (r 2 - 104#64, 104))
    (guard : ∀ q ∈ rs, Apart q (cell, 8)) : WitnessSaved p lib cell r heap :=
  h.copied host code (changes_copy changes frame) (changes_copy changes guard)

/-- The registers with a vector of `n` hashes at `c`. -/
structure WitnessRegs (cell c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The new block. -/
  u19 : u 19 = c
  /-- The place of the result. -/
  u20 : u 20 = r 10
  /-- The place of the flag. -/
  u21 : u 21 = r 12
  /-- The end of the block. -/
  u22 : u 22 = c + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- The end of the hashes. -/
  u24 : u 24 = c + BitVec.ofNat 64 (32 * n)
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The request for the block. -/
theorem witnessStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : BlockSite p H 4480 txs r m)
    (some : 0 < txs.length) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase, r, m⟩
      (Reached (coreRV64BlockWitnessMerkleRootBase + 80#64) fun u heap => ∃ b c,
        WitnessSaved p lib cell r heap ∧ WitnessRegs cell c txs.length r u ∧
        u 8 = c + 32#64 ∧ u 9 = b ∧ u 10 = c ∧ u 18 = BitVec.ofNat 64 txs.length ∧
        u 25 = BitVec.ofNat 64 (16 * txs.length) ∧
        Fresh p H (r 2 - 4480#64, 4480) c txs.length m heap ∧
        b.toNat + 16 * txs.length < 2 ^ 63 ∧ Rows p (TxRefAt p) 16 b txs heap) := by
  obtain ⟨link, stack, places, vector, small, room⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  obtain ⟨⟨shown, fixed⟩, b, first, last, fit, rows⟩ := vector
  have code' := code .blockWitnessMerkleRoot
  simp only [BitVec.add_assoc, addLiterals] at last
  rv_run code' 80
  rw [record_count (by omega)]
  have limit := small
  unfold largeLimit at limit
  refine leads_branch (fun yes => absurd yes.symm ?_) fun _ => ?_
  · have := offsets_ne (b := b) (show 0 < 16 * txs.length by omega) (by omega)
    rwa [BitVec.add_zero] at this
  rw [add_sub_cancel_word]
  rv_run code' 80
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · rw [toNat_small (by omega)] at yes
    exact absurd yes (by simp; omega)
  rv_run code' 80
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by simp; omega)) fun _ => ?_
  rv_run code' 80
  rw [row_size (by omega)]
  refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
  rv_run code' 80
  refine leads_pause (known := fun heap => WitnessSaved p lib cell r heap ∧
    Changes [(r 2 - 4480#64, 4480)] m heap ∧ Rows p (TxRefAt p) 16 b txs heap)
    ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, old, rows⟩
  have same := changes_frozen (p := p) old (by simpa using stack.write)
  obtain ⟨first, last⟩ := ends_frozen ⟨shown, fixed⟩ same first last
  have room' : ∃ k, H.room mid (k + units (32 * txs.length)) := by
    obtain ⟨k, all⟩ := room
    rw [(Heap.same old (by simpa using places.stack)).2.2]
    exact ⟨_, all⟩
  have host := saved.host
  have code := saved.code
  have pos : 0 < 32 * txs.length := by omega
  have few : 32 * txs.length ≤ largeLimit := by unfold largeLimit; omega
  rv_heap (leads_new (n := 32 * txs.length) cover) with q heap same keeps _
  rename_i grant
  obtain ⟨first, last⟩ := ends_frozen ⟨shown, fixed⟩ same first last
  obtain ⟨c, q10⟩ : ∃ c, q 10 = c := ⟨_, rfl⟩
  rw [q10] at grant
  have fresh := Fresh.granted places.stack old grant (by region) some
  have frame : Copy mid heap (r 2 - 104#64) (r 2 - 104#64) 104 := by
    refine keeps_copy keeps (fun i lt => ?_) (by simpa using by region)
    rw [(Heap.same old (by simpa using places.stack)).1]
    have part : Part (r 2 - 104#64, 104) (r 2 - 4480#64, 4480) := by region
    exact taken_part places.stack part i lt
  have saved := saved.copied (by assumption) (by assumption) frame
    (fixed_copy same guardFixed)
  have code := saved.code
  have host := saved.host
  have own := fresh.own
  have gap := (fresh.apart places.stack).symm
  have code' := code .blockWitnessMerkleRoot
  rv_run code'
  rw [record_count (by omega), row_size (by omega), add_sub_cancel_word]
  have wide : 32 * txs.length < 2 ^ 64 := by omega
  have below : Apart (r 2 + 18446744073709551456#64 - 4096#64, 4096) (c, 32 * txs.length) :=
    gap.mono (show Part _ (r 2 - 4480#64, 4480) by region)
  have frame : Apart (c, 32 * txs.length) (r 2 - 104#64, 104) :=
    gap.symm.mono_right (show Part _ (r 2 - 4480#64, 4480) by region)
  have guards : Apart (c, 32 * txs.length) (cell, 8) :=
    apart_fixed guardFixed own.write .refl .refl
  rv_call (leads_clear (n := 32 * txs.length) (be := 16) bytes) with q out changes ⟨q10', _⟩
  rw [show r 2 + 18446744073709551456#64 - 4096#64 = r 2 - 4256#64 by bv_omega] at changes
  have saved := saved.changed changes (by assumption) (by assumption)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨frame, by region⟩)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨guards, by region⟩)
  have rows : Rows p (TxRefAt p) 16 b txs out := by assumption
  have code' := saved.code .blockWitnessMerkleRoot
  rv_run code' 80
  rw [BitVec.add_comm _ c] at rows ⊢
  refine leads_pause (known := fun fin => Changes [(r 2 - 160#64, 56)] out fin ∧
    Rows p (TxRefAt p) 16 b txs fin) ⟨by region, rows⟩ ?_
  rintro fin ⟨stores, rows⟩
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
    (by simpa using by region) (by simpa using by region)
  have parts : Changes [(c, 32 * txs.length), (r 2 - 4480#64, 4480)] heap fin := by
    refine (changes_parts changes ?_).trans (changes_parts stores ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (by region)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq]
      exact .inr (by region)
  refine leads_branch (fun yes => absurd yes (row_ends (n := 1) (by omega) (by omega))) fun _ => ?_
  refine .done ⟨rfl, b, c, saved, ?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    fresh.changes parts, fit, rows⟩
  constructor <;> (try dsimp only) <;> rv_fact

/-- The hash of the coinbase stays zero. The copy loop has done the other
transactions `xs` and still has `ys`. -/
structure WitnessCopying (p : Permissions) (lib : Library) (cell b c : Word) (r : Nat → Word)
    (start : Memory) (xs ys : List Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : WitnessSaved p lib cell r heap
  /-- The registers that the loop does not change. -/
  regs : WitnessRegs cell c (xs.length + 1 + ys.length) r u
  /-- The number of leaves so far. -/
  u8 : u 8 = BitVec.ofNat 64 (xs.length + 1)
  /-- The record of the next transaction. -/
  u9 : u 9 = b + BitVec.ofNat 64 (16 * (xs.length + 1))
  /-- The place for the next hash. -/
  u15 : u 15 = c + BitVec.ofNat 64 (32 * (xs.length + 1))
  /-- The number of transactions. -/
  u18 : u 18 = BitVec.ofNat 64 (xs.length + 1 + ys.length)
  /-- The hashes. -/
  row : Hashes c (0 :: xs.map Tx.wtxid) heap
  /-- The records. -/
  rows : Rows p (TxRefAt p) 16 (b + BitVec.ofNat 64 (16 * (xs.length + 1))) ys heap
  /-- The changes of the loop. -/
  changes : Changes [(c, 32 * (xs.length + 1 + ys.length)), (r 2 - 4480#64, 4480)] start heap

/-- The bytes of the zero hash. -/
theorem zero_spelled (h : Zeros heap c 32) : Spells c (0 : Hash256).bytes heap := by
  intro i lt
  have small : i < 32 := by rwa [Hash256.bytes, Hash256.length_val] at lt
  have zero : (0 : Hash256).bytes = List.replicate 32 0 := by decide
  simp only [zero, List.getElem_replicate]
  exact h i small

set_option maxRecDepth 65536 in
/-- The first leaf. -/
theorem witnessFirst {start : Memory} {y : Tx} {ys : List Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480))
    (own : Owned p.readable p.writable 16 (c, 32 * (y :: ys).length))
    (gap : Apart (r 2 - 4480#64, 4480) (c, 32 * (y :: ys).length))
    (small : 64 * (y :: ys).length ≤ largeLimit)
    (saved : WitnessSaved p lib cell r start) (regs : WitnessRegs cell c (y :: ys).length r u)
    (u8 : u 8 = c + 32#64) (u9 : u 9 = b) (u10 : u 10 = c)
    (u18 : u 18 = BitVec.ofNat 64 (y :: ys).length)
    (u25 : u 25 = BitVec.ofNat 64 (16 * (y :: ys).length))
    (rows : Rows p (TxRefAt p) 16 b (y :: ys) start) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase + 80#64, u, start⟩ fun t =>
      t.pc = (if ys = [] then coreRV64BlockWitnessMerkleRootBase + 140#64
        else coreRV64BlockWitnessMerkleRootBase + 108#64) ∧
      WitnessCopying p lib cell b c r start [] ys t.regs t.mem := by
  obtain ⟨u2, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have limit := small
  unfold largeLimit at limit
  have dst := owned_slice own (o := 0) (k := 32) (by simp)
  rw [BitVec.add_zero] at dst
  have part : Part (c, 32) (c, 32 * (y :: ys).length) := .head (by simp)
  have gap' := gap.mono_right part
  have code' := code .blockWitnessMerkleRoot
  rv_run code'
  rw [add_sub_cancel_word]
  rv_call (leads_clear (n := 32) (be := 1) bytes) with q out changes ⟨q10', zeros⟩
  rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at changes
  obtain ⟨_, rows⟩ : _ ∧ Rows p (TxRefAt p) 16 (b + 16#64) ys out := by assumption
  have code' := code .blockWitnessMerkleRoot
  have count : (y :: ys).length = 0 + 1 + ys.length := by simp; omega
  rw [count] at u18 u22 u24 u25 limit
  rv_run code' 108 140
  rw [toNat_small (by omega)]
  have done (w : Nat → Word) (regs : WitnessRegs cell c (0 + 1 + ys.length) r w)
      (w8 : w 8 = 1#64) (w9 : w 9 = b + 16#64) (w15 : w 15 = c + 32#64)
      (w18 : w 18 = BitVec.ofNat 64 (0 + 1 + ys.length)) :
      WitnessCopying p lib cell b c r start [] ys w out := by
    refine ⟨?_, regs, w8, w9, w15, w18, ?_, rows, ?_⟩
    · refine saved.changed changes (by assumption) (by assumption) ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨gap'.symm.mono_right (by region), by region⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩
    · intro i lt
      obtain rfl : i = 0 := by simpa using lt
      rw [Nat.mul_zero, BitVec.add_zero]
      exact zero_spelled zeros
    · rw [List.length_nil, ← count]
      refine changes_parts changes ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl part, .inr (by region)⟩
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_ ?_⟩
    · rw [ite_eq_left (List.length_eq_zero_iff.mp (by omega))]
      rfl
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_ ?_⟩
    · rw [ite_eq_right]
      · rfl
      · rintro rfl
        exact no (by simp)
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- One hash. -/
theorem witnessCopy {start : Memory} {xs ys : List Tx} {y : Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480))
    (own : Owned p.readable p.writable 16 (c, 32 * (xs.length + 1 + (y :: ys).length)))
    (gap : Apart (r 2 - 4480#64, 4480) (c, 32 * (xs.length + 1 + (y :: ys).length)))
    (small : 64 * (xs.length + 1 + (y :: ys).length) ≤ largeLimit)
    (now : WitnessCopying p lib cell b c r start xs (y :: ys) u heap) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase + 108#64, u, heap⟩ fun t =>
      t.pc = (if ys = [] then coreRV64BlockWitnessMerkleRootBase + 140#64
        else coreRV64BlockWitnessMerkleRootBase + 108#64) ∧
      WitnessCopying p lib cell b c r start (xs ++ [y]) ys t.regs t.mem := by
  obtain ⟨saved, ⟨u2, u19, u20, u21, u22, u23, u24, kept⟩, u8, u9, u15, u18, row, rows,
    old⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  obtain ⟨⟨⟨shown, fixed⟩, t, ptr, tx⟩, rows⟩ := rows
  obtain ⟨text, textFixed⟩ := tx.object
  have wtxid := tx.wtxid
  have size : (y :: ys).length = ys.length + 1 := rfl
  have limit := small
  unfold largeLimit at limit
  have ptr : readLE start (b + BitVec.ofNat 64 (16 * (xs.length + 1))) 8 = t := by
    rw [← ptr]
    rv_fact
  have code' := code .blockWitnessMerkleRoot
  rv_run code'
  have dst := owned_slice own (o := 32 * (xs.length + 1)) (k := 32) (by omega)
  have part : Part (c + BitVec.ofNat 64 (32 * (xs.length + 1)), 32)
      (c, 32 * (xs.length + 1 + (y :: ys).length)) := part_slice (by omega)
  have gap' := gap.mono_right part
  have text' : Shown p.readable 1 (t + 89#64, 32) := shown_slice text (o := 89) (by decide)
  rv_call (leads_copy (n := 32) (al := 1) (be := 1) bytes) with q out changes ⟨q10, copied⟩
  rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at changes
  have rows : Rows p (TxRefAt p) 16 (b + BitVec.ofNat 64 (16 * (xs.length + 1)) + 16#64) ys
      out := by assumption
  have code' := code .blockWitnessMerkleRoot
  rv_run code' 108 140
  have next1 : BitVec.ofNat 64 (xs.length + 1) + 1#64 = BitVec.ofNat 64 (xs.length + 1 + 1) := by
    rw [BitVec.ofNat_add (xs.length + 1) 1]
  have next16 : b + (BitVec.ofNat 64 (16 * (xs.length + 1)) + 16#64) =
      b + BitVec.ofNat 64 (16 * (xs.length + 1 + 1)) := by
    rw [Nat.mul_succ 16 (xs.length + 1), BitVec.ofNat_add]
  have next32 : c + (BitVec.ofNat 64 (32 * (xs.length + 1)) + 32#64) =
      c + BitVec.ofNat 64 (32 * (xs.length + 1 + 1)) := by
    rw [Nat.mul_succ 32 (xs.length + 1), BitVec.ofNat_add]
  rw [BitVec.add_assoc, next16] at rows
  rw [next1, next16, next32, toNat_small (by omega), toNat_small (by omega)]
  have count : (xs ++ [y]).length = xs.length + 1 := by simp
  have total : (xs ++ [y]).length + 1 + ys.length = xs.length + 1 + (y :: ys).length := by
    rw [count, size]
    omega
  have done (w : Nat → Word) (regs : WitnessRegs cell c (xs.length + 1 + (y :: ys).length) r w)
      (w8 : w 8 = BitVec.ofNat 64 (xs.length + 1 + 1))
      (w9 : w 9 = b + BitVec.ofNat 64 (16 * (xs.length + 1 + 1)))
      (w15 : w 15 = c + BitVec.ofNat 64 (32 * (xs.length + 1 + 1)))
      (w18 : w 18 = BitVec.ofNat 64 (xs.length + 1 + (y :: ys).length)) :
      WitnessCopying p lib cell b c r start (xs ++ [y]) ys w out := by
    refine ⟨?_, total ▸ regs, by rw [count]; exact w8, by rw [count]; exact w9,
      by rw [count]; exact w15, by rw [total]; exact w18, ?_, by rw [count]; exact rows, ?_⟩
    · refine saved.changed changes (by assumption) (by assumption) ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨gap'.symm.mono_right (by region), by region⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩
    · have some : (0 :: xs.map Tx.wtxid).length = xs.length + 1 := by simp
      rw [List.map_append, List.map_singleton, ← List.cons_append]
      refine hashes_append (hashes_keep row changes ?_) ?_
      · rw [some]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        have := slice_apart (a := c) (o := 0) (k := 32 * (xs.length + 1))
          (q := 32 * (xs.length + 1)) (j := 32) (by omega) (by omega)
        rw [BitVec.add_zero] at this
        exact ⟨this, (gap.mono (by region)).mono_right (.head (by omega))⟩
      · rw [some]
        refine spells_copy wtxid ?_
        rw [Hash256.bytes, Hash256.length_val]
        exact copied
    · rw [total]
      refine old.trans (changes_parts changes ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl part, .inr (by region)⟩
  refine leads_branch (fun more => ?_) fun last => ?_
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_ ?_⟩
    · rw [ite_eq_right]
      · rfl
      · rintro rfl
        exact absurd more (by simp)
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_ ?_⟩
    · rw [ite_eq_left (List.length_eq_zero_iff.mp (by omega))]
      rfl
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact

/-- The copy loop. -/
theorem witnessLoop {start : Memory} {xs ys : List Tx} {y : Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480))
    (own : Owned p.readable p.writable 16 (c, 32 * n))
    (gap : Apart (r 2 - 4480#64, 4480) (c, 32 * n)) (small : 64 * n ≤ largeLimit)
    (size : xs.length + 1 + (y :: ys).length = n)
    (now : WitnessCopying p lib cell b c r start xs (y :: ys) u heap) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase + 108#64, u, heap⟩
      (Reached (coreRV64BlockWitnessMerkleRootBase + 140#64)
        (WitnessCopying p lib cell b c r start (xs ++ y :: ys) [])) := by
  induction ys generalizing xs y u heap with
  | nil =>
    subst size
    refine (witnessCopy stack own gap small now).mono fun t done => ?_
    rwa [ite_eq_left rfl] at done
  | cons z ys ih =>
    subst size
    refine (witnessCopy stack own gap small now).bind fun t done => ?_
    rw [ite_eq_right (by simp)] at done
    obtain ⟨pc, u, heap⟩ := t
    obtain ⟨rfl, now⟩ := done
    have := ih (by simp; omega) now
    rwa [List.append_assoc] at this

set_option maxRecDepth 65536 in
/-- All leaves are in the new vector. -/
theorem witnessFill (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : BlockSite p H 4480 txs r m)
    (some : 0 < txs.length) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase, r, m⟩
      (Reached (coreRV64BlockWitnessMerkleRootBase + 140#64) fun u heap => ∃ c,
        WitnessSaved p lib cell r heap ∧ WitnessRegs cell c txs.length r u ∧
        Fresh p H (r 2 - 4480#64, 4480) c txs.length m heap ∧
        Hashes c (witnessLeaves txs) heap) := by
  refine (witnessStart host code cover site some).bind ?_
  rintro ⟨_, u, start⟩ ⟨pc, b, c, saved, regs, u8, u9, u10, u18, u25, fresh, fit, rows⟩
  dsimp only at pc saved regs u8 u9 u10 u18 u25 fresh rows
  subst pc
  obtain ⟨link, stack, places, _, small, _⟩ := site
  have gap := (fresh.apart places.stack).symm
  match txs, some with
  | y :: ys, _ =>
  refine (witnessFirst stack fresh.own gap small saved regs u8 u9 u10 u18 u25 rows).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, now⟩
  dsimp only at at_ now
  have rest : Leads p lib ⟨pc, u, heap⟩ (Reached (coreRV64BlockWitnessMerkleRootBase + 140#64)
      (WitnessCopying p lib cell b c r start ys [])) := by
    cases ys with
    | nil =>
      rw [ite_eq_left rfl] at at_
      exact .done ⟨at_, now⟩
    | cons z ys =>
      rw [ite_eq_right (by simp)] at at_
      subst at_
      exact witnessLoop (n := (y :: z :: ys).length) (xs := []) stack fresh.own gap small
        (by simp; omega) now
  refine rest.mono ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  have regs := now.regs
  have changes := now.changes
  have row := now.row
  rw [List.length_nil, Nat.add_zero] at regs changes
  exact ⟨pc, c, now.saved, regs, fresh.changes changes, row⟩

set_option maxRecDepth 65536 in
/-- The call of `ComputeMerkleRoot`. -/
theorem witnessRoot (cover : RootCover p lib H) (site : BlockSite p H 4480 txs r m)
    (some : 0 < txs.length)
    (saved : WitnessSaved p lib cell r heap) (regs : WitnessRegs cell c txs.length r u)
    (fresh : Fresh p H (r 2 - 4480#64, 4480) c txs.length m heap)
    (row : Hashes c (witnessLeaves txs) heap) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase + 140#64, u, heap⟩
      (Reached (coreRV64BlockWitnessMerkleRootBase + 180#64) fun u heap =>
        WitnessSaved p lib cell r heap ∧ u 2 = r 2 - 160#64 ∧ u 20 = r 10 ∧ u 23 = cell ∧
        Keeps [3, 4, 26, 27] u r ∧
        Finished H (r 2 - 4480#64, 4480) (r 10) (r 12) txs.length (witnessLeaves txs) m heap) := by
  obtain ⟨link, stack, places, _, small, room⟩ := site
  obtain ⟨u2, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .blockWitnessMerkleRoot
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 160#64, 56)] heap mid ∧
    readLE mid (r 2 - 128#64) 8 = c ∧
    readLE mid (r 2 - 128#64 + 8#64) 8 = c + BitVec.ofNat 64 (32 * txs.length) ∧
    readLE mid (r 2 - 128#64 + 16#64) 8 = c + BitVec.ofNat 64 (32 * txs.length))
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, first, last, full⟩
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
    (by simpa using by region) (by simpa using by region)
  have block := fresh.apart places.stack
  have count := leaves_length some
  have row := hashes_keep row stores (by
    rw [count]
    simpa using (block.mono_right (show Part (r 2 - 160#64, 56) (r 2 - 4480#64, 4480) by
      region)).symm)
  have fresh := fresh.changes (changes_parts stores (by simpa using .inr (by region)))
  have code := saved.code
  have host := saved.host
  have more : ∃ k, H.room mid (k + units (64 * txs.length)) := by
    obtain ⟨k, all⟩ := room
    exact ⟨k, fresh.room _ all⟩
  refine leads_forget (known := fun w => w 1 = 6560134#64 ∧ w 2 = r 2 - 160#64 ∧ w 10 = r 10 ∧
    w 11 = r 2 - 128#64 ∧ w 12 = r 12 ∧ w 20 = r 10 ∧ w 23 = cell ∧
    Keeps [3, 4, 26, 27] w r)
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ ?_
  rintro w ⟨w1, w2, w10, w11, w12, w20, w23, others⟩
  have top : w 2 - 4320#64 = r 2 - 4480#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 4480#64, 4320) (r 2 - 4480#64, 4480) := .head (by decide)
  have object : Part (r 2 - 128#64, 24) (r 2 - 4480#64, 4480) := by region
  have ready := fresh.site (q := w) places (v := r 2 - 128#64) (by rw [top]; region) (by region)
    (by rw [top]; exact low) object (by rw [top]; region) small (by rw [w1]; decide) w10 w11 w12
  rv_heap (leads_merkleRoot host code cover ready (fresh.row count row first last full) count
    more) with q out same keeps ⟨q10, d, size, done⟩
  have places' : Places p H (r 2 - 4480#64, 4480) (w 10) (w 12) m := by rwa [w10, w12]
  have frame : Copy mid out (r 2 - 104#64) (r 2 - 104#64) 104 :=
    fresh.frame places' keeps (by region) (by rw [top]; region) (by region)
  have saved := saved.copied (by assumption) (by assumption) frame (fixed_copy same guardFixed)
  have code' := saved.code .blockWitnessMerkleRoot
  have first := done.first
  have full := done.full
  rv_run code' 180
  rcases Nat.eq_zero_or_pos size with zero | some
  · have null : d = 0#64 := by
      obtain ⟨eq, none⟩ := done.same zero
      exact eq.trans (fresh.null none)
    refine leads_branch (fun _ => ?_) fun no => absurd null no
    have finished := fresh.finish (q := w) (a := r 2 - 4256#64) (fin := out) places'
      (by rw [top]; exact low) object keeps done (fun pos => absurd zero (by omega)) (fun _ => rfl)
      (by region)
    rw [w10, w12] at finished
    refine .done ⟨rfl, saved, ?_, ?_, ?_, ?_, finished⟩
    · rv_fact
    · rv_fact
    · rv_fact
    · dsimp only
      rv_keeps
  · refine leads_branch (fun yes => absurd yes (done.live some).1) fun _ => ?_
    rv_run code'
    rw [add_sub_cancel_word]
    have wide : 32 * size < 2 ^ 64 := by have := done.wrap; omega
    obtain ⟨_, live⟩ := done.live some
    obtain ⟨held, clear⟩ := fresh.held (a := r 2 - 104#64) (k := 104) places.stack done (by region)
    have code := saved.code
    have host := saved.host
    rv_heap (leads_delete (n := 32 * size) cover.heaps) with q fin same keeps' _
    have deep : w 2 - 4096#64 = r 2 - 4256#64 := by rw [w2, BitVec.sub_sub]; rfl
    rw [deep] at keeps'
    have frame : Copy out fin (r 2 - 104#64) (r 2 - 104#64) 104 := by
      refine keeps_copy keeps' held ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨clear, by region⟩
    have saved := saved.copied (by assumption) (by assumption) frame (fixed_copy same guardFixed)
    have finished := fresh.finish (q := w) (a := r 2 - 4256#64) (fin := fin) places'
      (by rw [top]; exact low) object keeps done (fun _ => ?_) (fun none => absurd none (by omega))
      (by region)
    · rw [w10, w12] at finished
      refine .done ⟨rfl, saved, ?_, ?_, ?_, ?_, finished⟩
      · rv_fact
      · rv_fact
      · rv_fact
      · dsimp only
        rv_keeps
    · rwa [← deep]

set_option maxRecDepth 65536 in
/-- The function returns. -/
theorem witnessEnd {post : State → Prop} (stack : Owned p.readable p.writable 16
      (r 2 - 4480#64, 4480)) (saved : WitnessSaved p lib cell r heap) (u2 : u 2 = r 2 - 160#64)
    (u20 : u 20 = r 10) (u23 : u 23 = cell) (kept : Keeps [3, 4, 26, 27] u r)
    (next : ∀ q, q 10 = r 10 → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase + 180#64, u, heap⟩ post := by
  have code' := saved.code .blockWitnessMerkleRoot
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- `BlockWitnessMerkleRoot` stores the root and the flag of the model for the leaves of the
witness tree. -/
theorem leads_witnessMerkleRoot (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : RootCover p lib H) (site : BlockSite p H 4480 txs r m)
    (some : 0 < txs.length) :
    Leads p lib ⟨coreRV64BlockWitnessMerkleRootBase, r, m⟩
      (Handed H ⟨coreRV64BlockWitnessMerkleRootBase, r, m⟩
        [(r 10, 32), (r 12, flagSize (r 12)), (r 2 - 4480#64, 4480)] fun q heap =>
        q 10 = r 10 ∧ Finished H (r 2 - 4480#64, 4480) (r 10) (r 12) txs.length
          (witnessLeaves txs) m heap) := by
  refine (witnessFill host code cover.heaps site some).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, c, saved, regs, fresh, row⟩
  dsimp only at pc saved regs fresh row
  subst pc
  refine (witnessRoot cover site some saved regs fresh row).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, saved, u2, u20, u23, kept, done⟩
  dsimp only at pc saved u2 u20 u23 kept done
  subst pc
  exact witnessEnd site.stack saved u2 u20 u23 kept fun q q10 top kept =>
    handed_back site.link rfl top kept done.keeps ⟨q10, done⟩

end BtcLean.Impl.ISA.RV64.Chain
