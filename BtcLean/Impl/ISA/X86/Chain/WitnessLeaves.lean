import BtcLean.Impl.ISA.RV64.Chain.WitnessLeaves
import BtcLean.Impl.ISA.X86.Chain.Leaves
import BtcLean.Impl.ISA.X86.Chain.Leaves.LeavesSite
import BtcLean.Impl.ISA.X86.Chain.Leaves.WtxCopying

/-!
  # Core's `BlockWitnessMerkleRoot` on x86-64

  The function copies the witness hash of every transaction but the first into a new vector and
  computes the root from it. The first leaf is zero.

  Checked claims:
  * `leads_wtxRoot`: the function stores the root and the flag of the model for the witness
    leaves of the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Fresh Places Finished Hashes Rows TxRefAt flagSize rootRanges
  record_count record_size ends_frozen row_size row_count offsets_ne row_ends ofNat_zero witnessLeaves leaves_length zero_spelled owned_slice
  hashes_append hashes_keep slice_apart spells_copy part_slice shown_slice words_same changes_copy
  taken_part add_sub_cancel_word changes_parts changes_frozen keeps_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b c : Word} {n : Nat}
  {m mid heap : Memory} {r u : Nat → Word} {g : Flags} {txs : List Tx}

/-- What the function has after its first part: a new block for the hashes at `c`, and the
records of the transactions at `b`. -/
def WtxFresh (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (txs : List Tx) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  ∃ b c, InsertSaved p fs r m heap ∧ readLE heap (r 4 - 152#64) 8 = r 2 ∧
    WtxRegs b c txs.length r u ∧ u 7 = c ∧ u 9 = c + 32#64 ∧
    u 8 = BitVec.ofNat 64 (16 * txs.length) ∧
    Fresh (user p) H (r 4 - 4472#64, 4480) c txs.length m heap ∧
    b.toNat + 16 * txs.length < 2 ^ 63 ∧ Rows (user p) (TxRefAt (user p)) 16 b txs heap

/-- The stack of the function, up to and including the return address. -/
theorem wtx_top : callView r 2 - BitVec.ofNat 64 4480 = r 4 - 4472#64 := by
  change r 4 + 8#64 - 4480#64 = _
  bv_omega

set_option maxRecDepth 65536 in
/-- The function requests a block and clears it. -/
theorem wtxRootBlock (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : LeavesSite p H 4480 txs r m) (some : 0 < txs.length)
    (saved : InsertSaved p fs r m mid) (old : Changes [(r 4 - 4472#64, 4480)] m mid)
    (flag : readLE mid (r 4 - 152#64) 8 = r 2) (u4 : u 4 = r 4 - 152#64) (u12 : u 12 = r 7)
    (u6 : u 6 = r 6) (u5 : u 5 = BitVec.ofNat 64 txs.length)
    (u0 : u 0 = BitVec.ofNat 64 (16 * txs.length)) (df : Forward u) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 304#64, u, g, mid, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 110#64) fs (WtxFresh p H fs r txs m)) := by
  obtain ⟨link, _, _, stack, places, vector, small, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  rw [wtx_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480) := wtx_top ▸ stack
  obtain ⟨given, b, first, last, fit, rows⟩ := vector
  have same := changes_frozen (p := user p) old (by simpa using stack.write)
  change RV64.Chain.Given (user p) 8 (r 6 + 80#64, 24) at given
  change readLE m (r 6 + 80#64) 8 = b at first
  change readLE m (r 6 + 80#64 + 8#64) 8 = _ at last
  simp only [BitVec.add_assoc, addLiterals] at last
  obtain ⟨first', last'⟩ := ends_frozen given same first last
  have shown : Shown (reads p) 8 (r 6 + 80#64, 24) := given.1
  have fixed : Fixed (writes p) (r 6 + 80#64, 24) := given.2
  have limit := small
  unfold largeLimit at limit
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  rw [toNat_small (by omega), ite_eq_left (show txs.length ≤ 288230376151711743 by omega),
    row_size (by omega)]
  refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 4472#64, 4480)] mid out ∧
    InsertSaved p fs r m out ∧ readLE out (r 4 - 152#64) 8 = r 2 ∧
    readLE out (r 4 - 160#64) 8 = 8516591#64) ⟨by region, ?_, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved first' last' same flag
  rintro out ⟨stores, saved, flag, ret⟩
  replace old := old.trans stores
  have same := changes_frozen (p := user p) old (by simpa using stack.write)
  obtain ⟨first, last⟩ := ends_frozen given same first last
  replace rows := rows.frozen same
  clear stores same
  obtain ⟨sameTaken, _, sameRoom⟩ := Heap.same (H := H) old (by simpa using places.stack)
  have room' : ∃ k, H.room out (k + units (32 * txs.length)) := by
    obtain ⟨k, all⟩ := room
    rw [sameRoom]
    exact ⟨_, all⟩
  x_heap (leads_new (H := H) (n := 32 * txs.length) cover
    (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551456#64 = r 4 - 160#64 by x_fact, ret, Wide.Canonical]
      decide)
    (small := by unfold largeLimit; omega) (some := by omega) (room := room'))
    with q start same keeps grant
  obtain ⟨c, q0⟩ : ∃ c, q 0 = c := ⟨_, rfl⟩
  rw [q0] at grant
  rw [show r 4 + 18446744073709547360#64 = r 4 - 4256#64 by x_fact] at grant keeps
  have fresh : Fresh (user p) H (r 4 - 4472#64, 4480) c txs.length m start :=
    .granted places.stack old grant (by region) some
  have frame (a : Word) (j : Nat) (part : Part (a, j) (r 4 - 4472#64, 4480))
      (gap : Apart (r 4 - 4256#64, 4096) (a, j)) : Copy out start a a j := by
    refine keeps_copy keeps (fun i lt => ?_) (by simpa using gap)
    rw [sameTaken]
    exact taken_part places.stack part i lt
  replace saved := saved.copied host same (frame _ _ (by region) (by region))
  replace flag : readLE start (r 4 - 152#64) 8 = r 2 := by
    have := frame (r 4 - 152#64) 8 (by region) (by region)
    x_fact
  obtain ⟨first, last⟩ := ends_frozen given same first last
  clear old sameTaken sameRoom ret frame same keeps grant room'
  have gap : Apart (r 4 - 4472#64, 4480) (c, 32 * txs.length) := (fresh.apart places.stack).symm
  have own : Owned (reads p) (writes p) 16 (c, 32 * txs.length) := fresh.own
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  have count : (b + BitVec.ofNat 64 (16 * txs.length) - b).sshiftRight 4 =
      BitVec.ofNat 64 txs.length := record_count (by omega)
  rw [add_sub_cancel_word] at count
  have bytes' : BitVec.ofNat 64 txs.length <<< 5 = BitVec.ofNat 64 (32 * txs.length) :=
    row_size (by omega)
  simp only [add_sub_cancel_word, count, bytes'] at code rows ⊢
  refine leads_pause (known := fun mid => Changes [(r 4 - 160#64, 40)] start mid ∧
    InsertSaved p fs r m mid ∧ readLE mid (r 4 - 152#64) 8 = r 2 ∧
    readLE mid (r 4 - 160#64) 8 = 8516648#64 ∧
    readLE mid (r 4 - 144#64) 8 = BitVec.ofNat 64 (16 * txs.length) ∧
    readLE mid (r 4 - 136#64) 8 = BitVec.ofNat 64 txs.length ∧
    readLE mid (r 4 - 128#64) 8 = c + 32#64 ∧ Rows (user p) (TxRefAt (user p)) 16 b txs mid)
    ⟨by region, ?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, rows⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved first last flag rows
  rintro mid ⟨old, saved, flag, ret, at8, at10, at9, rows⟩
  have wide : 32 * txs.length < 2 ^ 64 := by omega
  x_call (leads_clear (n := 32 * txs.length) (be := 16) bytes (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551456#64 = r 4 - 160#64 by x_fact, ret, Wide.Canonical]
      decide)) with q out changes ⟨q0', _⟩
  rw [show r 4 + 18446744073709547360#64 = r 4 - 4256#64 by x_fact] at changes
  have frame (a : Word) (j : Nat) (part : Part (a, j) (r 4 - 4472#64, 4480))
      (off : Apart (r 4 - 4256#64, 4096) (a, j)) : Copy mid out a a j := by
    refine changes_copy changes ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(gap.mono part).symm, off⟩
  have same := changes_frozen (p := user p) changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨own.write, by region⟩)
  replace saved := saved.copied host same (frame _ _ (by region) (by region))
  have spills := frame (r 4 - 152#64) 32 (by region) (by region)
  replace flag : readLE out (r 4 - 152#64) 8 = r 2 := by x_fact
  replace at8 : readLE out (r 4 - 144#64) 8 = BitVec.ofNat 64 (16 * txs.length) := by x_fact
  replace at10 : readLE out (r 4 - 136#64) 8 = BitVec.ofNat 64 txs.length := by x_fact
  replace at9 : readLE out (r 4 - 128#64) 8 = c + 32#64 := by x_fact
  have parts : Changes [(c, 32 * txs.length), (r 4 - 4472#64, 4480)] start out := by
    refine (changes_parts old ?_).trans (changes_parts changes ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq]
      exact .inr (by region)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (by region)⟩
  clear old changes frame spills same ret
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockWitnessMerkleRoot
  x_run code' 110
  refine leads_branch (fun yes => absurd yes (row_ends (n := 1) (by omega) (by omega))) fun _ => ?_
  rw [bytes', BitVec.add_comm _ c] at code rows ⊢
  refine leads_pause (known := fun fin => Changes [(r 4 - 120#64, 24)] out fin ∧
    InsertSaved p fs r m fin ∧ readLE fin (r 4 - 152#64) 8 = r 2 ∧
    Rows (user p) (TxRefAt (user p)) 16 b txs fin) ⟨by region, ?_, by x_fact, rows⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, flag, rows⟩
  have all : Changes [(c, 32 * txs.length), (r 4 - 4472#64, 4480)] start fin := by
    refine parts.trans (changes_parts stores ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq]
    exact .inr (by region)
  refine reached ⟨b, c, saved, flag, ?_, by x_fact, by x_fact, by x_fact, fresh.changes all, fit,
    rows⟩
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The start of the function. -/
theorem wtxRootStart (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : LeavesSite p H 4480 txs r m)
    (some : 0 < txs.length) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase, r, g, m, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 110#64) fs (WtxFresh p H fs r txs m)) := by
  have site' := site
  obtain ⟨link, df, _, stack, places, vector, small, _⟩ := site'
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480) := wtx_top ▸ stack
  obtain ⟨given, b, first, last, fit, rows⟩ := vector
  change readLE m (r 6 + 80#64) 8 = b at first
  change readLE m (r 6 + 80#64 + 8#64) 8 = _ at last
  simp only [BitVec.add_assoc, addLiterals] at last
  have shown : Shown (reads p) 8 (r 6 + 80#64, 24) := given.1
  have fixed : Fixed (writes p) (r 6 + 80#64, 24) := given.2
  have limit := small
  unfold largeLimit at limit
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  rw [record_count (by omega), add_sub_cancel_word]
  refine leads_pause (known := fun out => Changes [(r 4 - 4472#64, 4480)] m out ∧
    InsertSaved p fs r m out ∧ readLE out (r 4 - 152#64) 8 = r 2) ⟨by region, ?_, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro out ⟨old, saved, flag⟩
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · have := offsets_ne (b := b) (show 0 < 16 * txs.length by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact absurd yes.symm this
  refine wtxRootBlock host cover site some saved old flag ?_ ?_ ?_ ?_ ?_ ?_
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The first leaf. -/
theorem wtxRootFirst {start : Memory} {y : Tx} {ys : List Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480))
    (own : Owned (reads p) (writes p) 16 (c, 32 * (y :: ys).length))
    (gap : Apart (r 4 - 4472#64, 4480) (c, 32 * (y :: ys).length))
    (small : 64 * (y :: ys).length ≤ largeLimit) (saved : InsertSaved p fs r m start)
    (flag : readLE start (r 4 - 152#64) 8 = r 2) (regs : WtxRegs b c (y :: ys).length r u)
    (u7 : u 7 = c) (u9 : u 9 = c + 32#64)
    (u8 : u 8 = BitVec.ofNat 64 (16 * (y :: ys).length))
    (rows : Rows (user p) (TxRefAt (user p)) 16 b (y :: ys) start) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 110#64, u, g, start, fs⟩
      (Reached (if ys = [] then coreAMD64BlockWitnessMerkleRootBase + 190#64
          else coreAMD64BlockWitnessMerkleRootBase + 152#64) fs
        (WtxCopying p fs b c r m start [] ys)) := by
  obtain ⟨u4, u12, u3, u5, u14, u13, u15, df⟩ := regs
  have ⟨guard, guardFixed, _, bytes, _⟩ := host
  have limit := small
  unfold largeLimit at limit
  have dst : Owned (reads p) (writes p) 1 (c, 32) := by
    have := owned_slice own (o := 0) (k := 32) (by simp)
    rwa [BitVec.add_zero] at this
  have part : Part (c, 32) (c, 32 * (y :: ys).length) := .head (by simp)
  have gap' := gap.mono_right part
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_pause (known := fun mid => Changes [(r 4 - 160#64, 24)] start mid ∧
    InsertSaved p fs r m mid ∧ readLE mid (r 4 - 152#64) 8 = r 2 ∧
    readLE mid (r 4 - 160#64) 8 = 8516352#64 ∧
    readLE mid (r 4 - 144#64) 8 = BitVec.ofNat 64 (16 * (y :: ys).length) ∧
    Rows (user p) (TxRefAt (user p)) 16 b (y :: ys) mid)
    ⟨by region, ?_, by x_fact, by x_fact, by x_fact, rows⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg flag rows
  rintro mid ⟨old, saved, flag, ret, at8, rows⟩
  x_call (leads_clear (n := 32) (be := 1) bytes (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551456#64 = r 4 - 160#64 by x_fact, ret, Wide.Canonical]
      decide)) with q out changes ⟨q0, zeros⟩
  rw [show r 4 + 18446744073709547360#64 = r 4 - 4256#64 by x_fact] at changes
  have frame (a : Word) (j : Nat) (inside : Part (a, j) (r 4 - 4472#64, 4480))
      (off : Apart (r 4 - 4256#64, 4096) (a, j)) : Copy mid out a a j := by
    refine changes_copy changes ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(gap'.mono inside).symm, off⟩
  have same := changes_frozen (p := user p) changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨dst.write, by region⟩)
  replace saved := saved.copied host same (frame _ _ (by region) (by region))
  have spills := frame (r 4 - 152#64) 16 (by region) (by region)
  replace flag : readLE out (r 4 - 152#64) 8 = r 2 := by x_fact
  replace at8 : readLE out (r 4 - 144#64) 8 = BitVec.ofNat 64 (16 * (y :: ys).length) := by x_fact
  have count : (y :: ys).length = ([] : List Tx).length + 1 + ys.length := by
    simp
    omega
  have parts : Changes [(c, 32 * (y :: ys).length), (r 4 - 4472#64, 4480)] start out := by
    refine (changes_parts old ?_).trans (changes_parts changes ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq]
      exact .inr (by region)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl part, .inr (by region)⟩
  clear old changes frame spills same ret
  have code' := saved.code .blockWitnessMerkleRoot
  x_run code' 152 190
  rw [toNat_small (by omega)]
  have done (w : Nat → Word) (w4 : w 4 = q 4) (w12 : w 12 = q 12) (w3 : w 3 = q 3)
      (w5 : w 5 = q 5) (w14 : w 14 = q 14) (w13 : w 13 = q 13) (w15 : w 15 = q 15)
      (w2 : w 2 = 1#64) (w0 : w 0 = 0#64) (dw : Forward w) :
      WtxCopying p fs b c r m start [] ys w out := by
    refine ⟨saved, flag, ?_, w2, w0, ?_, rows.2, ?_⟩
    · rw [← count]
      constructor <;> x_fact
    · intro i lt
      obtain rfl : i = 0 := by simpa using lt
      rw [Nat.mul_zero, BitVec.add_zero]
      exact zero_spelled zeros
    · rwa [← count]
  refine leads_branch (fun few => ?_) fun many => ?_
  · have none : ys = [] := List.length_eq_zero_iff.mp (by
      rw [List.length_cons] at few
      change _ ≤ 16 at few
      omega)
    rw [ite_eq_left none]
    refine reached (done _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals x_fact
  · have some : ys ≠ [] := fun none => many (by simp [none])
    x_run code' 152
    rw [ite_eq_right some]
    refine reached (done _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- One hash. -/
theorem wtxRootCopy {start : Memory} {xs ys : List Tx} {y : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480))
    (own : Owned (reads p) (writes p) 16 (c, 32 * (xs.length + 1 + (y :: ys).length)))
    (gap : Apart (r 4 - 4472#64, 4480) (c, 32 * (xs.length + 1 + (y :: ys).length)))
    (small : 64 * (xs.length + 1 + (y :: ys).length) ≤ largeLimit)
    (now : WtxCopying p fs b c r m start xs (y :: ys) u heap) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 152#64, u, g, heap, fs⟩
      (Reached (if ys = [] then coreAMD64BlockWitnessMerkleRootBase + 190#64
          else coreAMD64BlockWitnessMerkleRootBase + 152#64) fs
        (WtxCopying p fs b c r m start (xs ++ [y]) ys)) := by
  obtain ⟨saved, flag, ⟨u4, u12, u3, u5, u14, u13, u15, df⟩, u2, u0, row, rows, old⟩ := now
  have ⟨guard, guardFixed, _, _, _⟩ := host
  obtain ⟨⟨⟨shown, fixed⟩, t, ptr, tx⟩, rows⟩ := rows
  obtain ⟨text, textFixed⟩ := tx.object
  have wtxid := tx.wtxid
  have size : (y :: ys).length = ys.length + 1 := rfl
  have limit := small
  unfold largeLimit at limit
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockWitnessMerkleRoot
  obtain ⟨a, from_⟩ : ∃ a, b + BitVec.ofNat 64 (16 * (xs.length + 1)) = a := ⟨_, rfl⟩
  obtain ⟨e, to_⟩ : ∃ e, c + BitVec.ofNat 64 (32 * (xs.length + 1)) = e := ⟨_, rfl⟩
  -- The code adds the size of the records so far to the address of the first record.
  have from0 : b + (BitVec.ofNat 64 (16 * xs.length) + 16#64) = a := by
    rw [← from_, Nat.mul_succ, BitVec.ofNat_add]
  have ptr0 : readLE heap (b + (BitVec.ofNat 64 (16 * xs.length) + 16#64)) 8 = t := by
    rwa [from0, ← from_]
  have shown0 : Shown (reads p) 8 (b + (BitVec.ofNat 64 (16 * xs.length) + 16#64), 16) := by
    rw [from0, ← from_]
    exact shown
  rw [from_] at shown fixed ptr rows
  change Fixed (writes p) (t, _) at textFixed
  have dst : Owned (reads p) (writes p) 1 (e, 32) :=
    to_ ▸ owned_slice own (o := 32 * (xs.length + 1)) (k := 32) (by omega)
  have part : Part (e, 32) (c, 32 * (xs.length + 1 + (y :: ys).length)) :=
    to_ ▸ part_slice (by omega)
  have more (out : Memory) (stores : Changes [(e, 32)] heap out) :
      Changes [(c, 32 * (xs.length + 1 + (y :: ys).length)), (r 4 - 4472#64, 4480)] start out :=
    old.trans (changes_parts stores (by simpa using .inl part))
  clear old
  have gap' := gap.mono_right part
  have text' : Shown (reads p) 1 (t + 89#64, 32) := shown_slice text (o := 89) (by decide)
  have away : Apart (e, 32) (t + 89#64, 32) := apart_fixed textFixed dst.write .refl (by region)
  x_run code' 152 190
  have double : BitVec.ofNat 64 (16 * xs.length) <<< 1 = BitVec.ofNat 64 (32 * xs.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, toNat_small (by omega), toNat_small (by omega), Nat.shiftLeft_eq]
    omega
  have start0 : e = c + (BitVec.ofNat 64 (32 * xs.length) + 32#64) := by
    rw [← to_, Nat.mul_succ, BitVec.ofNat_add]
  have to0 : c + (BitVec.ofNat 64 (32 * xs.length) + 32#64) = e := start0.symm
  have to1 : c + (BitVec.ofNat 64 (32 * xs.length) + 40#64) = e + 8#64 := by
    rw [start0]
    bv_omega
  have to2 : c + (BitVec.ofNat 64 (32 * xs.length) + 48#64) = e + 16#64 := by
    rw [start0]
    bv_omega
  have to3 : c + (BitVec.ofNat 64 (32 * xs.length) + 56#64) = e + 24#64 := by
    rw [start0]
    bv_omega
  have next1 : BitVec.ofNat 64 (xs.length + 1) + 1#64 = BitVec.ofNat 64 (xs.length + 1 + 1) := by
    rw [BitVec.ofNat_add (xs.length + 1) 1]
  have next0 : BitVec.ofNat 64 (16 * xs.length) + 16#64 = BitVec.ofNat 64 (16 * (xs.length + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have next16 : a + 16#64 = b + BitVec.ofNat 64 (16 * (xs.length + 1 + 1)) := by
    rw [← from_, Nat.mul_succ 16 (xs.length + 1), BitVec.ofNat_add, BitVec.add_assoc]
  simp only [double, to0, to1, to2, to3] at code rows ⊢
  rw [next1, next0, toNat_small (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(e, 32)] heap out ∧
    Copy heap out e (t + 89#64) 32 ∧ InsertSaved p fs r m out ∧
    readLE out (r 4 - 152#64) 8 = r 2 ∧
    Rows (user p) (TxRefAt (user p)) 16 (a + 16#64) ys out)
    ⟨by region, ?_, ?_, by x_fact, rows⟩ ?_
  · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
    all_goals x_fact
  · constructor <;> x_fact
  rintro out ⟨stores, copied, saved, flag, rows⟩
  have count : (xs ++ [y]).length = xs.length + 1 := by simp
  have total : (xs ++ [y]).length + 1 + ys.length = xs.length + 1 + (y :: ys).length := by
    rw [count, size]
    omega
  refine .done ⟨?_, rfl, saved, flag, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    by_cases none : ys = []
    · rw [ite_eq_left none, none, ite_eq_right (by simp)]
      rfl
    · have := List.length_pos_iff.mpr none
      rw [ite_eq_right none, ite_eq_left (by omega)]
      rfl
  · rw [total]
    constructor <;> x_fact
  · rw [count]
    x_fact
  · rw [count]
    x_fact
  · have some : (0 :: xs.map Tx.wtxid).length = xs.length + 1 := by simp
    rw [List.map_append, List.map_singleton, ← List.cons_append]
    refine hashes_append (hashes_keep row stores ?_) ?_
    · rw [some]
      have := slice_apart (a := c) (o := 0) (k := 32 * (xs.length + 1))
        (q := 32 * (xs.length + 1)) (j := 32) (by omega) (by omega)
      rw [BitVec.add_zero, to_] at this
      simpa using this
    · rw [some, to_]
      refine spells_copy wtxid ?_
      rw [Hash256.bytes, Hash256.length_val]
      exact copied
  · rwa [count, ← next16]
  · rw [total]
    exact more out stores

/-- The copy loop. -/
theorem wtxRootLoop {start : Memory} {xs ys : List Tx} {y : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480))
    (own : Owned (reads p) (writes p) 16 (c, 32 * n))
    (gap : Apart (r 4 - 4472#64, 4480) (c, 32 * n)) (small : 64 * n ≤ largeLimit)
    (size : xs.length + 1 + (y :: ys).length = n)
    (now : WtxCopying p fs b c r m start xs (y :: ys) u heap) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 152#64, u, g, heap, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 190#64) fs
        (WtxCopying p fs b c r m start (xs ++ y :: ys) [])) := by
  induction ys generalizing xs y u g heap with
  | nil =>
    subst size
    have := wtxRootCopy (g := g) host stack own gap small now
    rwa [ite_eq_left rfl] at this
  | cons z ys ih =>
    subst size
    refine from_there (wtxRootCopy host stack own gap small now) fun u g heap now => ?_
    rw [ite_eq_right (by simp)]
    have := ih (g := g) (by simp; omega) now
    rwa [List.append_assoc] at this

/-- What the function has with all leaves in the new vector at `c`. -/
def WtxFilled (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (txs : List Tx) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  ∃ b c, InsertSaved p fs r m heap ∧ readLE heap (r 4 - 152#64) 8 = r 2 ∧
    WtxRegs b c txs.length r u ∧
    Fresh (user p) H (r 4 - 4472#64, 4480) c txs.length m heap ∧
    Hashes c (witnessLeaves txs) heap

set_option maxRecDepth 65536 in
/-- All leaves are in the new vector. -/
theorem wtxRootFill (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : LeavesSite p H 4480 txs r m)
    (some : 0 < txs.length) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase, r, g, m, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 190#64) fs
        (WtxFilled p H fs r txs m)) := by
  refine from_there (wtxRootStart host code cover site some) fun u g start now => ?_
  obtain ⟨b, c, saved, flag, regs, u7, u9, u8, fresh, fit, rows⟩ := now
  obtain ⟨_, _, _, stack, places, _, small, _⟩ := site
  rw [wtx_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480) := wtx_top ▸ stack
  have gap := (fresh.apart places.stack).symm
  match txs, some with
  | y :: ys, _ =>
  refine from_there (wtxRootFirst host stack fresh.own gap small saved flag regs u7 u9 u8 rows)
    fun u g heap now => ?_
  have rest : Leads p lib ⟨if ys = [] then coreAMD64BlockWitnessMerkleRootBase + 190#64
        else coreAMD64BlockWitnessMerkleRootBase + 152#64, u, g, heap, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 190#64) fs
        (WtxCopying p fs b c r m start ys [])) := by
    cases ys with
    | nil =>
      rw [ite_eq_left rfl]
      exact reached now
    | cons z ys =>
      rw [ite_eq_right (by simp)]
      exact wtxRootLoop (n := (y :: z :: ys).length) (xs := []) host stack fresh.own gap small
        (by simp; omega) now
  refine rest.mono ?_
  rintro t ⟨pc, seg, now⟩
  have regs := now.regs
  have changes := now.changes
  rw [List.length_nil, Nat.add_zero] at regs changes
  exact ⟨pc, seg, b, c, now.saved, now.flag, regs, fresh.changes changes, now.row⟩

set_option maxRecDepth 65536 in
/-- The call of `ComputeMerkleRoot`. -/
theorem wtxRootCall (host : Host p lib fs) (cover : MerkleCover p lib H)
    (site : LeavesSite p H 4480 txs r m) (some : 0 < txs.length) (now : WtxFilled p H fs r txs m u heap) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 190#64, u, g, heap, fs⟩
      (Reached (coreAMD64BlockWitnessMerkleRootBase + 266#64) fs fun q out =>
        InsertSaved p fs r m out ∧ q 4 = r 4 - 152#64 ∧ q 12 = r 7 ∧ Forward q ∧
        Finished H (r 4 - 4472#64, 4480) (r 7) (r 2) txs.length (witnessLeaves txs) m out) := by
  obtain ⟨b, c, saved, flag, ⟨u4, u12, u3, u5, u14, u13, u15, df⟩, fresh, row⟩ := now
  obtain ⟨_, _, _, stack, places, _, small, room⟩ := site
  have ⟨guard, guardFixed, _, _, _⟩ := host
  rw [wtx_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480) := wtx_top ▸ stack
  change Places (user p) H (r 4 - 4472#64, 4480) (r 7) (r 2) m at places
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 160#64, 96)] heap mid ∧
    InsertSaved p fs r m mid ∧ readLE mid (r 4 - 160#64) 8 = 8516467#64 ∧
    readLE mid (r 4 - 88#64) 8 = c ∧
    readLE mid (r 4 - 88#64 + 8#64) 8 = c + BitVec.ofNat 64 (32 * txs.length) ∧
    readLE mid (r 4 - 88#64 + 16#64) 8 = c + BitVec.ofNat 64 (32 * txs.length))
    ⟨by region, ?_, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro mid ⟨stores, saved, ret, first, last, full⟩
  have gap := (fresh.apart places.stack).symm
  have low : Part (r 4 - 160#64, 96) (r 4 - 4472#64, 4480) := by region
  replace row := hashes_keep row stores (by
    rw [leaves_length some]
    simpa using gap.mono low)
  replace fresh := fresh.changes (changes_parts stores (by simpa using .inr low))
  clear stores low gap
  refine leads_known (known := fun w => w 4 = r 4 - 160#64 ∧ w 7 = r 7 ∧
    w 6 = r 4 - 88#64 ∧ w 2 = r 2 ∧ w 12 = r 7 ∧ Forward w)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro w ⟨w4, w7, w6, w2, w12, df⟩
  have top : w 4 - 4312#64 = r 4 - 4472#64 := by rw [w4, BitVec.sub_sub]; rfl
  have inside : Part (r 4 - 4472#64, 4320) (r 4 - 4472#64, 4480) := .head (by decide)
  have object : Part (r 4 - 88#64, 24) (r 4 - 4472#64, 4480) := by region
  have link : Canonical (readLE mid (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  have call := leads_leavesRoot (g := g) (xs := witnessLeaves txs) (q := w) host saved.code cover
    fresh places link df (by rw [top]; region) (by rw [top]; exact inside) (by region) object
    (by rw [top]; region) small w7 w6 w2 (leaves_length some) row first last full room
  x_heap call with q out same keeps ⟨q0, d, size, done⟩
  rw [show r 4 + 18446744073709551528#64 = r 4 - 88#64 by x_fact] at keeps done
  have places' : Places (user p) H (r 4 - 4472#64, 4480) (callView w 10) (callView w 12) m := by
    change Places _ _ _ (w 7) (w 2) m
    rwa [w7, w2]
  have view : callView w 2 - 4320#64 = r 4 - 4472#64 := view_stack.trans top
  have frame : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 :=
    fresh.frame places' keeps (by region) (by rw [view]; region) (by region)
  replace saved := saved.copied host same frame
  have ends : readLE out (r 4 - 88#64) 8 = d ∧
      readLE out (r 4 - 72#64) 8 = d + BitVec.ofNat 64 (32 * size) := by
    have full := done.full
    rw [show r 4 - 88#64 + 16#64 = r 4 - 72#64 by bv_omega] at full
    exact ⟨done.first, full⟩
  obtain ⟨at0, at16⟩ := ends
  have finish (fin : Memory)
      (gone : 0 < size → H.Release [(r 4 - 4472#64, 4480)] out fin d (32 * size))
      (none : size = 0 → fin = out) :
      Finished H (r 4 - 4472#64, 4480) (r 7) (r 2) txs.length (witnessLeaves txs) m fin := by
    have := fresh.finish places' (by rw [view]; exact inside) object keeps done gone none
      .refl
    change Finished H _ (w 7) (w 2) _ _ m fin at this
    rwa [w7, w2] at this
  have held := fresh.held (a := r 4 - 4472#64) (k := 4480) places.stack done .refl
  clear ret frame same keeps first last full
  have code' := saved.code .blockWitnessMerkleRoot
  x_run code' 266
  rcases Nat.eq_zero_or_pos size with zero | some
  · have null : d = 0#64 := by
      obtain ⟨eq, none⟩ := done.same zero
      exact eq.trans (fresh.null none)
    refine leads_branch (fun _ => ?_) fun no => absurd null no
    exact reached ⟨saved, by x_fact, by x_fact, by x_fact,
      finish out (fun pos => absurd zero (by omega)) fun _ => rfl⟩
  · refine leads_branch (fun yes => absurd yes (done.live some).1) fun _ => ?_
    x_run code'
    rw [add_sub_cancel_word]
    have wide : 32 * size < 2 ^ 64 := by have := done.wrap; omega
    obtain ⟨own, clear_⟩ := held
    obtain ⟨_, live⟩ := done.live some
    have low : Part (r 4 + 18446744073709551456#64, 8) (r 4 - 4472#64, 4480) := by region
    have pushed (z : Word) :
        Changes [(r 4 - 4472#64, 4480)] out (storeLE 8 out (r 4 + 18446744073709551456#64) z) := by
      region
    have block (z : Word) :
        H.block (storeLE 8 out (r 4 + 18446744073709551456#64) z) d (32 * size) := by
      rwa [(Heap.same (pushed z) (by simpa using own)).2.1]
    have still (z : Word) :
        InsertSaved p fs r m (storeLE 8 out (r 4 + 18446744073709551456#64) z) := by
      refine saved.copied host (changes_frozen (p := user p) (pushed z)
        (by simpa using stack.write)) ?_
      exact changes_copy (rs := [(r 4 + 18446744073709551456#64, 8)]) (by region)
        (by simpa using by region)
    have mine (z : Word) :
        H.Owned (storeLE 8 out (r 4 + 18446744073709551456#64) z) (r 4 - 64#64) 72 := by
      rw [Heap.Owned, (Heap.same (pushed z) (by simpa using own)).1]
      exact taken_part own (by region)
    x_heap (leads_delete (H := H) (n := 32 * size) cover.heaps (small := wide)
      (block := block _)) with q fin same keeps release
    replace saved := (still _).copied host same (keeps_copy keeps (mine _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨clear_.mono_right (by region), by region⟩))
    refine reached ⟨saved, by x_fact, by x_fact, by x_fact, finish fin (fun _ => ?_) fun none =>
      absurd none (by omega)⟩
    exact release_before own (pushed _) release (by simpa using by region)

set_option maxRecDepth 65536 in
/-- The function returns. -/
theorem wtxRootEnd {post : State → Prop} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480))
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 152#64) (u12 : u 12 = r 7)
    (df : Forward u)
    (next : ∀ q g, q 0 = r 7 → q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase + 266#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockWitnessMerkleRoot
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- `BlockWitnessMerkleRoot` stores the root and the flag of the model for the witness leaves of
the transactions. -/
theorem leads_wtxRoot (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : MerkleCover p lib H) (site : LeavesSite p H 4480 txs r m) (some : 0 < txs.length) :
    Leads p lib ⟨coreAMD64BlockWitnessMerkleRootBase, r, g, m, fs⟩
      (Handed H ⟨coreAMD64BlockWitnessMerkleRootBase, r, g, m, fs⟩
        [(r 7, 32), (r 2, flagSize (r 2)), (r 4 - 4472#64, 4480)] fun q heap => q 0 = r 7 ∧
          Finished H (r 4 - 4472#64, 4480) (r 7) (r 2) txs.length (witnessLeaves txs) m heap) := by
  refine from_there (wtxRootFill host code cover.heaps site some) fun u g mid now => ?_
  refine from_there (wtxRootCall host cover site some now) fun u g heap ⟨saved, u4, u12, df, done⟩ => ?_
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4480) :=
    wtx_top ▸ site.view.stack
  exact wtxRootEnd host site.link stack saved u4 u12 df fun q g q0 top kept df =>
    handed_back rfl top kept df done.keeps ⟨q0, done⟩

end BtcLean.Impl.ISA.X86.Chain
