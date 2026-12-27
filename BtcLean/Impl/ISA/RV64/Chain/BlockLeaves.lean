import BtcLean.Impl.ISA.RV64.Chain.Leaves
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # Core's `BlockMerkleRoot` on RV64

  The function copies the hash of every transaction into a new vector and
  computes the root from it.

  Checked claims:
  * `leads_blockMerkleRoot`: the function stores the root and the flag of the
    model for the hashes of the transactions.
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

/-- The number of records of 16 bytes between two addresses. -/
theorem record_count (small : 16 * n < 2 ^ 63) :
    (b + BitVec.ofNat 64 (16 * n) - b).sshiftRight 4 = BitVec.ofNat 64 n := by
  rw [add_sub_cancel_word]
  apply BitVec.eq_of_toNat_eq
  have low : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sshiftRight_of_msb_false (by rw [BitVec.msb_eq_decide, low]; simp; omega), low,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The size of the records. -/
theorem record_size (small : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_small small, toNat_small (by omega), Nat.shiftLeft_eq]
  omega

/-- What the caller of a merkle root function provides, with `size` bytes for the
stack. -/
structure BlockSite (p : Permissions) (H : Heap (Data p)) (size : Nat) (txs : List Tx)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - BitVec.ofNat 64 size, size)
  /-- The places for the results. -/
  places : Places p H (r 2 - BitVec.ofNat 64 size, size) (r 10) (r 12) m
  /-- The transactions of the block. -/
  vector : TxsAt p (r 11 + 80#64) txs m
  /-- The number of transactions is not too large. -/
  small : 64 * txs.length ≤ largeLimit
  /-- There is room for the blocks. -/
  room : ∃ k, H.room m (k + units (64 * txs.length) + units (32 * txs.length))

/-- The ends of the records do not change. -/
theorem ends_frozen {a d : Word} (h : Given p 8 (a + 80#64, 24)) (same : Frozen p m heap)
    (first : readLE m (a + 80#64) 8 = b) (last : readLE m (a + 88#64) 8 = d) :
    readLE heap (a + 80#64) 8 = b ∧ readLE heap (a + 88#64) 8 = d := by
  have last' := h.field same 8 8 (by decide)
  simp only [word, BitVec.add_assoc, addLiterals] at last'
  exact ⟨(h.first same 8 (by decide)).trans first, last'.trans last⟩

/-- The memory of the function's frame. -/
structure BlockSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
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
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem BlockSaved.copied (h : BlockSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 88#64) (r 2 - 88#64) 88)
    (guard : Copy mid heap cell cell 8) : BlockSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := h
  constructor <;> rv_fact

/-- The frame survives changes elsewhere. -/
theorem BlockSaved.changed {rs : List (Word × Nat)} (h : BlockSaved p lib cell r mid)
    (changes : Changes rs mid heap) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap) (frame : ∀ q ∈ rs, Apart q (r 2 - 88#64, 88))
    (guard : ∀ q ∈ rs, Apart q (cell, 8)) : BlockSaved p lib cell r heap :=
  h.copied host code (changes_copy changes frame) (changes_copy changes guard)

/-- The registers with a vector of `n` hashes at `c`. -/
structure BlockRegs (cell c : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 144#64
  /-- The place of the result. -/
  u18 : u 18 = r 10
  /-- The new block. -/
  u19 : u 19 = c
  /-- The place of the flag. -/
  u20 : u 20 = r 12
  /-- The end of the block. -/
  u21 : u 21 = c + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- The end of the hashes. -/
  u23 : u 23 = c + BitVec.ofNat 64 (32 * n)
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The request for the block. -/
theorem blockStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : BlockSite p H 4464 txs r m) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase, r, m⟩
      (Reached (coreRV64BlockMerkleRootBase + 68#64) fun u heap => ∃ b c,
        BlockSaved p lib cell r heap ∧ BlockRegs cell c txs.length r u ∧
        u 8 = b ∧ u 9 = BitVec.ofNat 64 txs.length ∧
        Fresh p H (r 2 - 4464#64, 4464) c txs.length m heap ∧
        b.toNat + 16 * txs.length < 2 ^ 63 ∧ Rows p (TxRefAt p) 16 b txs heap) := by
  obtain ⟨link, stack, places, vector, small, room⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  obtain ⟨⟨shown, fixed⟩, b, first, last, fit, rows⟩ := vector
  have code' := code .blockMerkleRoot
  simp only [BitVec.add_assoc, addLiterals] at last
  rv_run code' 68
  rw [record_count (by omega)]
  have limit := small
  unfold largeLimit at limit
  rcases Nat.eq_zero_or_pos txs.length with zero | some
  · rw [zero, Nat.mul_zero, BitVec.add_zero, BitVec.sub_self]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rv_run code' 68
    refine leads_pause (known := fun heap => BlockSaved p lib cell r heap ∧
      Changes [(r 2 - 4464#64, 4464)] m heap ∧ Rows p (TxRefAt p) 16 b txs heap)
      ⟨?_, by region, by assumption⟩ ?_
    · constructor <;> rv_fact
    rintro heap ⟨saved, old, rows⟩
    refine .done ⟨rfl, b, 0#64, saved, ?_, by rv_fact, by rv_fact, .none places.stack old,
      by omega, rows⟩
    constructor <;> (try dsimp only) <;> rv_fact
  · refine leads_branch (fun yes => absurd yes.symm ?_) fun _ => ?_
    · have := offsets_ne (b := b) (show 0 < 16 * txs.length by omega) (by omega)
      rwa [BitVec.add_zero] at this
    rw [add_sub_cancel_word]
    rv_run code' 68
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toNat_small (by omega)] at yes
      exact absurd yes (by simp; omega)
    rv_run code' 68
    rw [toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by simp; omega)) fun _ => ?_
    rv_run code' 68
    rw [row_size (by omega)]
    refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
    rv_run code' 68
    refine leads_pause (known := fun heap => BlockSaved p lib cell r heap ∧
      Changes [(r 2 - 4464#64, 4464)] m heap ∧ Rows p (TxRefAt p) 16 b txs heap)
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
    have frame : Copy mid heap (r 2 - 88#64) (r 2 - 88#64) 88 := by
      refine keeps_copy keeps (fun i lt => ?_) (by simpa using by region)
      rw [(Heap.same old (by simpa using places.stack)).1]
      have part : Part (r 2 - 88#64, 88) (r 2 - 4464#64, 4464) := by region
      exact taken_part places.stack part i lt
    have saved := saved.copied (by assumption) (by assumption) frame
      (fixed_copy same guardFixed)
    have code := saved.code
    have host := saved.host
    have own := fresh.own
    have gap := (fresh.apart places.stack).symm
    have code' := code .blockMerkleRoot
    rv_run code'
    rw [record_count (by omega), row_size (by omega)]
    have wide : 32 * txs.length < 2 ^ 64 := by omega
    have below : Apart (r 2 + 18446744073709551472#64 - 4096#64, 4096) (c, 32 * txs.length) :=
      gap.mono (show Part _ (r 2 - 4464#64, 4464) by region)
    have frame : Apart (c, 32 * txs.length) (r 2 - 88#64, 88) :=
      gap.symm.mono_right (show Part _ (r 2 - 4464#64, 4464) by region)
    have guards : Apart (c, 32 * txs.length) (cell, 8) :=
      apart_fixed guardFixed own.write .refl .refl
    rv_call (leads_clear (n := 32 * txs.length) (be := 16) bytes) with q out changes ⟨q10', _⟩
    rw [show r 2 + 18446744073709551472#64 - 4096#64 = r 2 - 4240#64 by bv_omega] at changes
    have saved := saved.changed changes (by assumption) (by assumption)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨frame, by region⟩)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨guards, by region⟩)
    have rows : Rows p (TxRefAt p) 16 b txs out := by assumption
    have code' := saved.code .blockMerkleRoot
    rv_run code' 68
    rw [BitVec.add_comm _ c] at rows ⊢
    refine leads_pause (known := fun fin => Changes [(r 2 - 144#64, 56)] out fin ∧
      Rows p (TxRefAt p) 16 b txs fin) ⟨by region, rows⟩ ?_
    rintro fin ⟨stores, rows⟩
    have same := changes_frozen (p := p) stores (by simpa using by region)
    have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
      (by simpa using by region) (by simpa using by region)
    have parts : Changes [(c, 32 * txs.length), (r 2 - 4464#64, 4464)] heap fin := by
      refine (changes_parts changes ?_).trans (changes_parts stores ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl .refl, .inr (by region)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq]
        exact .inr (by region)
    refine .done ⟨rfl, b, c, saved, ?_, by rv_fact, by rv_fact, fresh.changes parts, fit, rows⟩
    constructor <;> (try dsimp only) <;> rv_fact

/-- The copy loop has done the transactions `xs` and still has `ys`. -/
structure Copying (p : Permissions) (lib : Library) (cell b c : Word) (r : Nat → Word)
    (start : Memory) (xs ys : List Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : BlockSaved p lib cell r heap
  /-- The registers that the loop does not change. -/
  regs : BlockRegs cell c (xs.length + ys.length) r u
  /-- The record of the next transaction. -/
  u8 : u 8 = b + BitVec.ofNat 64 (16 * xs.length)
  /-- The end of the records. -/
  u9 : u 9 = b + BitVec.ofNat 64 (16 * (xs.length + ys.length))
  /-- The place for the next hash. -/
  u15 : u 15 = c + BitVec.ofNat 64 (32 * xs.length)
  /-- The hashes. -/
  row : Hashes c (xs.map Tx.txid) heap
  /-- The records. -/
  rows : Rows p (TxRefAt p) 16 (b + BitVec.ofNat 64 (16 * xs.length)) ys heap
  /-- The changes of the loop. -/
  changes : Changes [(c, 32 * (xs.length + ys.length)), (r 2 - 4464#64, 4464)] start heap

set_option maxRecDepth 65536 in
/-- One hash. -/
theorem blockCopy {start : Memory} {xs ys : List Tx} {y : Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 4464#64, 4464))
    (own : Owned p.readable p.writable 16 (c, 32 * (xs.length + (y :: ys).length)))
    (gap : Apart (r 2 - 4464#64, 4464) (c, 32 * (xs.length + (y :: ys).length)))
    (small : 64 * (xs.length + (y :: ys).length) ≤ largeLimit)
    (fit : b.toNat + 16 * (xs.length + (y :: ys).length) < 2 ^ 63)
    (now : Copying p lib cell b c r start xs (y :: ys) u heap) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase + 76#64, u, heap⟩ fun t =>
      t.pc = (if ys = [] then coreRV64BlockMerkleRootBase + 106#64
        else coreRV64BlockMerkleRootBase + 76#64) ∧
      Copying p lib cell b c r start (xs ++ [y]) ys t.regs t.mem := by
  obtain ⟨saved, ⟨u2, u18, u19, u20, u21, u22, u23, kept⟩, u8, u9, u15, row, rows,
    old⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  obtain ⟨⟨⟨shown, fixed⟩, t, ptr, tx⟩, rows⟩ := rows
  obtain ⟨text, textFixed⟩ := tx.object
  have txid := tx.txid
  have size : (y :: ys).length = ys.length + 1 := rfl
  have limit := small
  unfold largeLimit at limit
  have ptr : readLE start (b + BitVec.ofNat 64 (16 * xs.length)) 8 = t := by
    rw [← ptr]
    rv_fact
  have code' := code .blockMerkleRoot
  rv_run code'
  have dst := owned_slice own (o := 32 * xs.length) (k := 32) (by omega)
  have part : Part (c + BitVec.ofNat 64 (32 * xs.length), 32)
      (c, 32 * (xs.length + (y :: ys).length)) := part_slice (by omega)
  have gap' := gap.mono_right part
  have text' : Shown p.readable 1 (t + 57#64, 32) := shown_slice text (o := 57) (by decide)
  rv_call (leads_copy (n := 32) (al := 1) (be := 1) bytes) with q out changes ⟨q10, copied⟩
  rw [show r 2 - 144#64 - 4096#64 = r 2 - 4240#64 by rw [BitVec.sub_sub]; rfl] at changes
  have rows : Rows p (TxRefAt p) 16 (b + BitVec.ofNat 64 (16 * xs.length) + 16#64) ys out := by
    assumption
  have code' := code .blockMerkleRoot
  rv_run code' 76 106
  have next16 : b + (BitVec.ofNat 64 (16 * xs.length) + 16#64) =
      b + BitVec.ofNat 64 (16 * (xs.length + 1)) := by rw [Nat.mul_succ, BitVec.ofNat_add]
  have next32 : c + (BitVec.ofNat 64 (32 * xs.length) + 32#64) =
      c + BitVec.ofNat 64 (32 * (xs.length + 1)) := by rw [Nat.mul_succ, BitVec.ofNat_add]
  rw [BitVec.add_assoc, next16] at rows
  rw [next16, next32]
  have count : (xs ++ [y]).length = xs.length + 1 := by simp
  have total : (xs ++ [y]).length + ys.length = xs.length + (y :: ys).length := by
    rw [count, size]
    omega
  have done (w : Nat → Word) (regs : BlockRegs cell c (xs.length + (y :: ys).length) r w)
      (w8 : w 8 = b + BitVec.ofNat 64 (16 * (xs.length + 1)))
      (w9 : w 9 = b + BitVec.ofNat 64 (16 * (xs.length + (y :: ys).length)))
      (w15 : w 15 = c + BitVec.ofNat 64 (32 * (xs.length + 1))) :
      Copying p lib cell b c r start (xs ++ [y]) ys w out := by
    refine ⟨?_, total ▸ regs, by rw [count]; exact w8, by rw [total]; exact w9,
      by rw [count]; exact w15, ?_, by rw [count]; exact rows, ?_⟩
    · refine saved.changed changes (by assumption) (by assumption) ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨gap'.symm.mono_right (by region), by region⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩
    · rw [List.map_append, List.map_singleton]
      refine hashes_append (hashes_keep row changes ?_) ?_
      · rw [List.length_map]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        have := slice_apart (a := c) (o := 0) (k := 32 * xs.length) (q := 32 * xs.length)
          (j := 32) (by omega) (by omega)
        rw [BitVec.add_zero] at this
        exact ⟨this, (gap.mono (by region)).mono_right (.head (by omega))⟩
      · rw [List.length_map]
        refine spells_copy txid ?_
        rw [Hash256.bytes, Hash256.length_val]
        exact copied
    · rw [total]
      refine old.trans (changes_parts changes ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl part, .inr (by region)⟩
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_⟩
    · have : ys = [] := by
        by_contra some
        have := List.length_pos_iff.mpr some
        exact offsets_ne (by omega) (by omega) yes
      rw [ite_eq_left this]
      rfl
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact
  · refine .done ⟨?_, done _ ?_ ?_ ?_ ?_⟩
    · rw [ite_eq_right]
      · rfl
      · rintro rfl
        exact no rfl
    · constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    all_goals rv_fact

/-- The copy loop. -/
theorem blockLoop {start : Memory} {xs ys : List Tx} {y : Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 4464#64, 4464))
    (own : Owned p.readable p.writable 16 (c, 32 * n))
    (gap : Apart (r 2 - 4464#64, 4464) (c, 32 * n)) (small : 64 * n ≤ largeLimit)
    (fit : b.toNat + 16 * n < 2 ^ 63) (size : xs.length + (y :: ys).length = n)
    (now : Copying p lib cell b c r start xs (y :: ys) u heap) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase + 76#64, u, heap⟩
      (Reached (coreRV64BlockMerkleRootBase + 106#64)
        (Copying p lib cell b c r start (xs ++ y :: ys) [])) := by
  induction ys generalizing xs y u heap with
  | nil =>
    subst size
    refine (blockCopy stack own gap small fit now).mono fun t done => ?_
    rwa [ite_eq_left rfl] at done
  | cons z ys ih =>
    subst size
    refine (blockCopy stack own gap small fit now).bind fun t done => ?_
    rw [ite_eq_right (by simp)] at done
    obtain ⟨pc, u, heap⟩ := t
    obtain ⟨rfl, now⟩ := done
    have := ih (by simp; omega) now
    rwa [List.append_assoc] at this

set_option maxRecDepth 65536 in
/-- All hashes are in the new vector. -/
theorem blockFill (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : BlockSite p H 4464 txs r m) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase, r, m⟩
      (Reached (coreRV64BlockMerkleRootBase + 106#64) fun u heap => ∃ c,
        BlockSaved p lib cell r heap ∧ BlockRegs cell c txs.length r u ∧
        Fresh p H (r 2 - 4464#64, 4464) c txs.length m heap ∧
        Hashes c (txs.map Tx.txid) heap) := by
  refine (blockStart host code cover site).bind ?_
  rintro ⟨_, u, start⟩ ⟨pc, b, c, saved, regs, u8, u9, fresh, fit, rows⟩
  dsimp only at pc saved regs u8 u9 fresh rows
  subst pc
  have code' := saved.code .blockMerkleRoot
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, kept⟩ := regs'
  cases txs with
  | nil =>
    rv_run code' 106
    exact .done ⟨rfl, c, saved, regs, fresh, fun i lt => absurd lt (Nat.not_lt_zero _)⟩
  | cons y ys =>
    obtain ⟨link, stack, places, _, small, _⟩ := site
    have limit := small
    unfold largeLimit at limit
    rv_run code' 76 106
    refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by simp)) fun _ => ?_
    rv_run code' 76
    rw [record_size (by omega), BitVec.add_comm _ b]
    have gap := (fresh.apart places.stack).symm
    refine (blockLoop (n := (y :: ys).length) (xs := []) (y := y) (ys := ys) (start := start)
      stack fresh.own gap small fit (by simp) ⟨saved, ?_, ?_, ?_, ?_,
        fun i lt => absurd lt (Nat.not_lt_zero _), ?_, fun _ _ => rfl⟩).mono ?_
    · rw [List.length_nil, Nat.zero_add]
      constructor <;> rv_fact
    · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero]
      rv_fact
    · rw [List.length_nil, Nat.zero_add]
      rv_fact
    · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero]
      rv_fact
    · rwa [List.length_nil, Nat.mul_zero, BitVec.add_zero]
    · rintro ⟨_, u, heap⟩ ⟨pc, now⟩
      dsimp only at pc now
      have regs := now.regs
      have changes := now.changes
      rw [List.nil_append, List.length_nil, Nat.add_zero] at regs changes
      exact ⟨pc, c, now.saved, regs, fresh.changes changes, now.row⟩

set_option maxRecDepth 65536 in
/-- The call of `ComputeMerkleRoot`. -/
theorem blockRoot (cover : RootCover p lib H) (site : BlockSite p H 4464 txs r m)
    (saved : BlockSaved p lib cell r heap) (regs : BlockRegs cell c txs.length r u)
    (fresh : Fresh p H (r 2 - 4464#64, 4464) c txs.length m heap)
    (row : Hashes c (txs.map Tx.txid) heap) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase + 106#64, u, heap⟩
      (Reached (coreRV64BlockMerkleRootBase + 146#64) fun u heap =>
        BlockSaved p lib cell r heap ∧ u 2 = r 2 - 144#64 ∧ u 18 = r 10 ∧ u 22 = cell ∧
        Keeps [3, 4, 24, 25, 26, 27] u r ∧
        Finished H (r 2 - 4464#64, 4464) (r 10) (r 12) txs.length (txs.map Tx.txid) m heap) := by
  obtain ⟨link, stack, places, _, small, room⟩ := site
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .blockMerkleRoot
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 144#64, 56)] heap mid ∧
    readLE mid (r 2 - 112#64) 8 = c ∧
    readLE mid (r 2 - 112#64 + 8#64) 8 = c + BitVec.ofNat 64 (32 * txs.length) ∧
    readLE mid (r 2 - 112#64 + 16#64) 8 = c + BitVec.ofNat 64 (32 * txs.length))
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, first, last, full⟩
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.changed stores (saved.host.frozen same) (saved.code.frozen same)
    (by simpa using by region) (by simpa using by region)
  have block := fresh.apart places.stack
  have row := hashes_keep row stores (by
    simpa using (block.mono_right (show Part (r 2 - 144#64, 56) (r 2 - 4464#64, 4464) by
      region)).symm)
  have fresh := fresh.changes (changes_parts stores (by simpa using .inr (by region)))
  have code := saved.code
  have host := saved.host
  have count : (txs.map Tx.txid).length = txs.length := List.length_map _
  have more : ∃ k, H.room mid (k + units (64 * txs.length)) := by
    obtain ⟨k, all⟩ := room
    exact ⟨k, fresh.room _ all⟩
  refine leads_forget (known := fun w => w 1 = 6559766#64 ∧ w 2 = r 2 - 144#64 ∧ w 10 = r 10 ∧
    w 11 = r 2 - 112#64 ∧ w 12 = r 12 ∧ w 18 = r 10 ∧ w 22 = cell ∧
    Keeps [3, 4, 24, 25, 26, 27] w r)
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ ?_
  rintro w ⟨w1, w2, w10, w11, w12, w18, w22, others⟩
  have top : w 2 - 4320#64 = r 2 - 4464#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 4464#64, 4320) (r 2 - 4464#64, 4464) := .head (by decide)
  have object : Part (r 2 - 112#64, 24) (r 2 - 4464#64, 4464) := by region
  have ready := fresh.site (q := w) places (v := r 2 - 112#64) (by rw [top]; region) (by region)
    (by rw [top]; exact low) object (by rw [top]; region) small (by rw [w1]; decide) w10 w11 w12
  rv_heap (leads_merkleRoot host code cover ready (fresh.row count row first last full) count
    more) with q out same keeps ⟨q10, d, size, done⟩
  have places' : Places p H (r 2 - 4464#64, 4464) (w 10) (w 12) m := by rwa [w10, w12]
  have frame : Copy mid out (r 2 - 88#64) (r 2 - 88#64) 88 :=
    fresh.frame places' keeps (by region) (by rw [top]; region) (by region)
  have saved := saved.copied (by assumption) (by assumption) frame (fixed_copy same guardFixed)
  have code' := saved.code .blockMerkleRoot
  have first := done.first
  have full := done.full
  rv_run code' 146
  rcases Nat.eq_zero_or_pos size with zero | some
  · have null : d = 0#64 := by
      obtain ⟨eq, none⟩ := done.same zero
      exact eq.trans (fresh.null none)
    refine leads_branch (fun _ => ?_) fun no => absurd null no
    have finished := fresh.finish (q := w) (a := r 2 - 4240#64) (fin := out) places'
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
    obtain ⟨held, clear⟩ := fresh.held (a := r 2 - 88#64) (k := 88) places.stack done (by region)
    have code := saved.code
    have host := saved.host
    rv_heap (leads_delete (n := 32 * size) cover.heaps) with q fin same keeps' _
    have deep : w 2 - 4096#64 = r 2 - 4240#64 := by rw [w2, BitVec.sub_sub]; rfl
    rw [deep] at keeps'
    have frame : Copy out fin (r 2 - 88#64) (r 2 - 88#64) 88 := by
      refine keeps_copy keeps' held ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨clear, by region⟩
    have saved := saved.copied (by assumption) (by assumption) frame (fixed_copy same guardFixed)
    have finished := fresh.finish (q := w) (a := r 2 - 4240#64) (fin := fin) places'
      (by rw [top]; exact low) object keeps done (fun _ => ?_) (fun none => absurd none (by omega))
      (by region)
    · rw [w10, w12] at finished
      refine .done ⟨rfl, saved, ?_, ?_, ?_, ?_, finished⟩
      · rv_fact
      · rv_fact
      · rv_fact
      · dsimp only
        rv_keeps
    · rw [← deep]
      assumption

set_option maxRecDepth 65536 in
/-- The function returns. -/
theorem blockEnd {post : State → Prop} (stack : Owned p.readable p.writable 16
      (r 2 - 4464#64, 4464)) (saved : BlockSaved p lib cell r heap) (u2 : u 2 = r 2 - 144#64)
    (u18 : u 18 = r 10) (u22 : u 22 = cell) (kept : Keeps [3, 4, 24, 25, 26, 27] u r)
    (next : ∀ q, q 10 = r 10 → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase + 146#64, u, heap⟩ post := by
  have code' := saved.code .blockMerkleRoot
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- `BlockMerkleRoot` stores the root and the flag of the model for the hashes of
the transactions. -/
theorem leads_blockMerkleRoot (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : RootCover p lib H) (site : BlockSite p H 4464 txs r m) :
    Leads p lib ⟨coreRV64BlockMerkleRootBase, r, m⟩
      (Handed H ⟨coreRV64BlockMerkleRootBase, r, m⟩
        [(r 10, 32), (r 12, flagSize (r 12)), (r 2 - 4464#64, 4464)] fun q heap =>
        q 10 = r 10 ∧ Finished H (r 2 - 4464#64, 4464) (r 10) (r 12) txs.length
          (txs.map Tx.txid) m heap) := by
  refine (blockFill host code cover.heaps site).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, c, saved, regs, fresh, row⟩
  dsimp only at pc saved regs fresh row
  subst pc
  refine (blockRoot cover site saved regs fresh row).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, saved, u2, u18, u22, kept, done⟩
  dsimp only at pc saved u2 u18 u22 kept done
  subst pc
  exact blockEnd site.stack saved u2 u18 u22 kept fun q q10 top kept =>
    handed_back site.link rfl top kept done.keeps ⟨q10, done⟩

end BtcLean.Impl.ISA.RV64.Chain
