import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.X86.Chain.Leaves
import BtcLean.Impl.ISA.X86.Chain.Leaves.BlockCopying
import BtcLean.Impl.ISA.X86.Chain.Leaves.LeavesRegs
import BtcLean.Impl.ISA.X86.Chain.Leaves.LeavesSite

/-!
  # Core's `BlockMerkleRoot` on x86-64

  The function copies the hash of every transaction into a new vector and computes the root
  from it.

  Checked claims:
  * `leads_txRoot`: the function stores the root and the flag of the model for the hashes of the
    transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Fresh Places Finished Hashes Rows TxRefAt flagSize rootRanges
  record_count record_size ends_frozen row_size row_count offsets_ne ofNat_zero owned_slice
  hashes_append hashes_keep slice_apart spells_copy part_slice shown_slice words_same changes_copy
  taken_part add_sub_cancel_word changes_parts changes_frozen keeps_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b c : Word} {n : Nat}
  {m mid heap : Memory} {r u : Nat → Word} {g : Flags} {txs : List Tx}

/-- What the function has after its first part: a new block for the hashes at `c`, and the
records of the transactions at `b`. -/
def BlockFresh (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (txs : List Tx) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  ∃ b c, InsertSaved p fs r m heap ∧ LeavesRegs c txs.length r u ∧ u 3 = b ∧
    u 6 = BitVec.ofNat 64 txs.length ∧
    Fresh (user p) H (r 4 - 4440#64, 4448) c txs.length m heap ∧
    b.toNat + 16 * txs.length < 2 ^ 63 ∧ Rows (user p) (TxRefAt (user p)) 16 b txs heap

/-- The stack of the function, up to and including the return address. -/
theorem leaves_top : callView r 2 - BitVec.ofNat 64 4448 = r 4 - 4440#64 := by
  change r 4 + 8#64 - 4448#64 = _
  bv_omega

set_option maxRecDepth 65536 in
/-- The function requests a block and clears it. -/
theorem txRootBlock (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : LeavesSite p H 4448 txs r m) (some : 0 < txs.length)
    (saved : InsertSaved p fs r m mid) (old : Changes [(r 4 - 4440#64, 4448)] m mid)
    (u4 : u 4 = r 4 - 120#64) (u5 : u 5 = r 7) (u12 : u 12 = r 2) (u6 : u 6 = r 6)
    (u13 : u 13 = BitVec.ofNat 64 txs.length) (u2 : u 2 = BitVec.ofNat 64 (16 * txs.length))
    (df : Forward u) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase + 272#64, u, g, mid, fs⟩
      (Reached (coreAMD64BlockMerkleRootBase + 98#64) fs (BlockFresh p H fs r txs m)) := by
  obtain ⟨link, _, _, stack, places, vector, small, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  rw [leaves_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448) := leaves_top ▸ stack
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
  have code' := code .blockMerkleRoot
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  rw [toNat_small (by omega), ite_eq_left (show txs.length ≤ 288230376151711743 by omega),
    row_size (by omega)]
  refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 4440#64, 4448)] mid out ∧
    InsertSaved p fs r m out ∧ readLE out (r 4 - 128#64) 8 = 8516103#64) ⟨by region, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved first' last' same
  rintro out ⟨stores, saved, ret⟩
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
      rw [show r 4 + 18446744073709551488#64 = r 4 - 128#64 by x_fact, ret, Wide.Canonical]
      decide)
    (small := by unfold largeLimit; omega) (some := by omega) (room := room'))
    with q start same keeps grant
  obtain ⟨c, q0⟩ : ∃ c, q 0 = c := ⟨_, rfl⟩
  rw [q0] at grant
  rw [show r 4 + 18446744073709547392#64 = r 4 - 4224#64 by x_fact] at grant keeps
  have fresh : Fresh (user p) H (r 4 - 4440#64, 4448) c txs.length m start :=
    .granted places.stack old grant (by region) some
  have frame : Copy out start (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine keeps_copy keeps (fun i lt => ?_) (by simpa using by region)
    rw [sameTaken]
    exact taken_part places.stack (show Part (r 4 - 64#64, 72) (r 4 - 4440#64, 4448) by region) i lt
  replace saved := saved.copied host same frame
  obtain ⟨first, last⟩ := ends_frozen given same first last
  clear old sameTaken sameRoom ret frame same keeps grant room'
  have gap : Apart (r 4 - 4440#64, 4448) (c, 32 * txs.length) := (fresh.apart places.stack).symm
  have own : Owned (reads p) (writes p) 16 (c, 32 * txs.length) := fresh.own
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .blockMerkleRoot
  x_run code'
  rw [record_count (by omega), row_size (by omega)]
  have wide : 32 * txs.length < 2 ^ 64 := by omega
  x_call (leads_clear (n := 32 * txs.length) (be := 16) bytes) with q out changes ⟨q0', _⟩
  have parts : Changes [(c, 32 * txs.length), (r 4 - 4224#64, 4104)] start out := by
    refine (show Changes [(c, 32 * txs.length), (r 4 - 4224#64, 4104)] start _ by region).trans
      (changes_parts changes ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (by region)⟩
  clear changes
  have frame : Copy start out (r 4 - 64#64) (r 4 - 64#64) 72 := changes_copy parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(gap.mono (by region)).symm, by region⟩)
  have guards : Apart (c, 32 * txs.length) (fs + 40#64, 8) :=
    apart_fixed guardFixed own.write .refl .refl
  have cell : Copy start out (fs + 40#64) (fs + 40#64) 8 := changes_copy parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨guards, by region⟩)
  x_run code' 98
  rw [row_size (by omega), BitVec.add_comm _ c] at code rows ⊢
  refine leads_pause (known := fun fin => Changes [(r 4 - 120#64, 24)] out fin ∧
    InsertSaved p fs r m fin ∧ Rows (user p) (TxRefAt (user p)) 16 b txs fin)
    ⟨by region, ?_, rows⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, rows⟩
  have all : Changes [(c, 32 * txs.length), (r 4 - 4440#64, 4448)] start fin := by
    refine (changes_parts parts ?_).trans (changes_parts stores ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (by region)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq]
      exact .inr (by region)
  refine reached ⟨b, c, saved, ?_, by x_fact, by x_fact, fresh.changes all, fit, rows⟩
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The start of the function. Without transactions it needs no block. -/
theorem txRootStart (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : LeavesSite p H 4448 txs r m) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase, r, g, m, fs⟩
      (Reached (coreAMD64BlockMerkleRootBase + 98#64) fs (BlockFresh p H fs r txs m)) := by
  have site' := site
  obtain ⟨link, df, _, stack, places, vector, small, _⟩ := site'
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  rw [leaves_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448) := leaves_top ▸ stack
  obtain ⟨given, b, first, last, fit, rows⟩ := vector
  change readLE m (r 6 + 80#64) 8 = b at first
  change readLE m (r 6 + 80#64 + 8#64) 8 = _ at last
  simp only [BitVec.add_assoc, addLiterals] at last
  have shown : Shown (reads p) 8 (r 6 + 80#64, 24) := given.1
  have fixed : Fixed (writes p) (r 6 + 80#64, 24) := given.2
  have limit := small
  unfold largeLimit at limit
  have code' := code .blockMerkleRoot
  x_run code'
  rw [record_count (by omega), add_sub_cancel_word]
  refine leads_pause (known := fun out => Changes [(r 4 - 4440#64, 4448)] m out ∧
    InsertSaved p fs r m out) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro out ⟨old, saved⟩
  rcases Nat.eq_zero_or_pos txs.length with zero | some
  · rw [zero, Nat.mul_zero, BitVec.add_zero]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    have code' := saved.code .blockMerkleRoot
    x_run code' 98
    have none : txs = [] := List.length_eq_zero_iff.mp zero
    subst none
    refine reached ⟨b, 0#64, saved, ?_, by x_fact, ?_, .none places.stack old, fit, trivial⟩
    · constructor <;> x_fact
      all_goals rfl
    · rfl
  · refine leads_branch (fun yes => ?_) fun _ => ?_
    · have := offsets_ne (b := b) (show 0 < 16 * txs.length by omega) (by omega)
      rw [BitVec.add_zero] at this
      exact absurd yes.symm this
    refine txRootBlock host cover site some saved old ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- One hash. -/
theorem txRootCopy {start : Memory} {xs ys : List Tx} {y : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448))
    (own : Owned (reads p) (writes p) 16 (c, 32 * (xs.length + (y :: ys).length)))
    (gap : Apart (r 4 - 4440#64, 4448) (c, 32 * (xs.length + (y :: ys).length)))
    (small : 64 * (xs.length + (y :: ys).length) ≤ largeLimit)
    (fit : b.toNat + 16 * (xs.length + (y :: ys).length) < 2 ^ 63)
    (now : BlockCopying p fs b c r m start xs (y :: ys) u heap) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase + 120#64, u, g, heap, fs⟩
      (Reached (if ys = [] then coreAMD64BlockMerkleRootBase + 154#64
          else coreAMD64BlockMerkleRootBase + 120#64) fs
        (BlockCopying p fs b c r m start (xs ++ [y]) ys)) := by
  obtain ⟨saved, ⟨u4, u5, u12, u7, u13, u15, df⟩, u0, u6, u2, row, rows, old⟩ := now
  have ⟨guard, guardFixed, _, _, _⟩ := host
  obtain ⟨⟨⟨shown, fixed⟩, t, ptr, tx⟩, rows⟩ := rows
  obtain ⟨text, textFixed⟩ := tx.object
  have txid := tx.txid
  have size : (y :: ys).length = ys.length + 1 := rfl
  have limit := small
  unfold largeLimit at limit
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  have code' := code .blockMerkleRoot
  obtain ⟨a, from_⟩ : ∃ a, b + BitVec.ofNat 64 (16 * xs.length) = a := ⟨_, rfl⟩
  obtain ⟨e, to_⟩ : ∃ e, c + BitVec.ofNat 64 (32 * xs.length) = e := ⟨_, rfl⟩
  rw [from_] at shown fixed ptr rows u0
  rw [to_] at u2
  change Shown (reads p) 8 (a, 16) at shown
  change Fixed (writes p) (t, _) at textFixed
  have dst : Owned (reads p) (writes p) 1 (e, 32) :=
    to_ ▸ owned_slice own (o := 32 * xs.length) (k := 32) (by omega)
  have part : Part (e, 32) (c, 32 * (xs.length + (y :: ys).length)) :=
    to_ ▸ part_slice (by omega)
  have more (out : Memory) (stores : Changes [(e, 32)] heap out) :
      Changes [(c, 32 * (xs.length + (y :: ys).length))] start out :=
    old.trans (changes_parts stores (by simpa using part))
  clear old
  have gap' := gap.mono_right part
  have text' : Shown (reads p) 1 (t + 57#64, 32) := shown_slice text (o := 57) (by decide)
  have away : Apart (e, 32) (t + 57#64, 32) := apart_fixed textFixed dst.write .refl (by region)
  x_run code' 120 154
  have next16 : a + 16#64 = b + BitVec.ofNat 64 (16 * (xs.length + 1)) := by
    rw [← from_, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have next32 : e + 32#64 = c + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
    rw [← to_, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  refine leads_pause (known := fun out => Changes [(e, 32)] heap out ∧
    Copy heap out e (t + 57#64) 32 ∧ InsertSaved p fs r m out ∧
    Rows (user p) (TxRefAt (user p)) 16 (a + 16#64) ys out) ⟨by region, ?_, ?_, rows⟩ ?_
  · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
    all_goals x_fact
  · constructor <;> x_fact
  rintro out ⟨stores, copied, saved, rows⟩
  have count : (xs ++ [y]).length = xs.length + 1 := by simp
  have total : (xs ++ [y]).length + ys.length = xs.length + (y :: ys).length := by
    rw [count, size]
    omega
  refine .done ⟨?_, rfl, saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [next16]
    by_cases none : ys = []
    · rw [ite_eq_left none, none, ite_eq_left (by simp)]
      rfl
    · have := List.length_pos_iff.mpr none
      rw [ite_eq_right none, ite_eq_right (offsets_ne (by omega) (by omega))]
      rfl
  · rw [total]
    constructor <;> x_fact
  · rw [count, ← next16]
    x_fact
  · rw [total]
    x_fact
  · rw [count, ← next32]
    x_fact
  · rw [List.map_append, List.map_singleton]
    refine hashes_append (hashes_keep row stores ?_) ?_
    · rw [List.length_map]
      have := slice_apart (a := c) (o := 0) (k := 32 * xs.length) (q := 32 * xs.length)
        (j := 32) (by omega) (by omega)
      rw [BitVec.add_zero, to_] at this
      simpa using this
    · rw [List.length_map, to_]
      refine spells_copy txid ?_
      rw [Hash256.bytes, Hash256.length_val]
      exact copied
  · rwa [count, ← next16]
  · rw [total]
    exact more out stores

/-- The copy loop. -/
theorem txRootLoop {start : Memory} {xs ys : List Tx} {y : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448))
    (own : Owned (reads p) (writes p) 16 (c, 32 * n))
    (gap : Apart (r 4 - 4440#64, 4448) (c, 32 * n)) (small : 64 * n ≤ largeLimit)
    (fit : b.toNat + 16 * n < 2 ^ 63) (size : xs.length + (y :: ys).length = n)
    (now : BlockCopying p fs b c r m start xs (y :: ys) u heap) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase + 120#64, u, g, heap, fs⟩
      (Reached (coreAMD64BlockMerkleRootBase + 154#64) fs
        (BlockCopying p fs b c r m start (xs ++ y :: ys) [])) := by
  induction ys generalizing xs y u g heap with
  | nil =>
    subst size
    have := txRootCopy (g := g) host stack own gap small fit now
    rwa [ite_eq_left rfl] at this
  | cons z ys ih =>
    subst size
    refine from_there (txRootCopy host stack own gap small fit now) fun u g heap now => ?_
    rw [ite_eq_right (by simp)]
    have := ih (g := g) (by simp; omega) now
    rwa [List.append_assoc] at this

/-- What the function has with all hashes in the new vector at `c`. -/
def BlockFilled (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (txs : List Tx) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  ∃ c, InsertSaved p fs r m heap ∧ LeavesRegs c txs.length r u ∧
    Fresh (user p) H (r 4 - 4440#64, 4448) c txs.length m heap ∧
    Hashes c (txs.map Tx.txid) heap

set_option maxRecDepth 65536 in
/-- All hashes are in the new vector. -/
theorem txRootFill (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : LeavesSite p H 4448 txs r m) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase, r, g, m, fs⟩
      (Reached (coreAMD64BlockMerkleRootBase + 154#64) fs (BlockFilled p H fs r txs m)) := by
  refine from_there (txRootStart host code cover site) fun u g start now => ?_
  obtain ⟨b, c, saved, regs, u3, u6, fresh, fit, rows⟩ := now
  have code' := saved.code .blockMerkleRoot
  have regs' := regs
  obtain ⟨u4, u5, u12, u7, u13, u15, df⟩ := regs'
  cases txs with
  | nil =>
    x_run code' 154
    exact reached ⟨c, saved, regs, fresh, fun i lt => absurd lt (Nat.not_lt_zero _)⟩
  | cons y ys =>
    obtain ⟨_, _, _, stack, places, _, small, _⟩ := site
    rw [leaves_top] at places
    replace stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448) := leaves_top ▸ stack
    have limit := small
    unfold largeLimit at limit
    x_run code' 120 154
    refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by simp)) fun _ => ?_
    x_run code' 120
    rw [record_size (by omega), BitVec.add_comm _ b]
    have gap := (fresh.apart places.stack).symm
    refine (txRootLoop (n := (y :: ys).length) (xs := []) (y := y) (ys := ys) (start := start)
      host stack fresh.own gap small fit (by simp) ⟨saved, ?_, ?_, ?_, ?_,
        fun i lt => absurd lt (Nat.not_lt_zero _), ?_, fun _ _ => rfl⟩).mono ?_
    · rw [List.length_nil, Nat.zero_add]
      constructor <;> x_fact
    · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero]
      x_fact
    · rw [List.length_nil, Nat.zero_add]
      x_fact
    · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero]
      x_fact
    · rwa [List.length_nil, Nat.mul_zero, BitVec.add_zero]
    · rintro t ⟨pc, seg, now⟩
      have regs := now.regs
      have changes := now.changes
      rw [List.nil_append, List.length_nil, Nat.add_zero] at regs changes
      exact ⟨pc, seg, c, now.saved, regs, fresh.changes (changes.mono (by simp)), now.row⟩

set_option maxRecDepth 65536 in
/-- The call of `ComputeMerkleRoot`. -/
theorem txRootCall (host : Host p lib fs) (cover : MerkleCover p lib H)
    (site : LeavesSite p H 4448 txs r m) (now : BlockFilled p H fs r txs m u heap) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase + 154#64, u, g, heap, fs⟩
      (Reached (coreAMD64BlockMerkleRootBase + 228#64) fs fun q out =>
        InsertSaved p fs r m out ∧ q 4 = r 4 - 120#64 ∧ q 5 = r 7 ∧ Forward q ∧
        Finished H (r 4 - 4440#64, 4448) (r 7) (r 2) txs.length (txs.map Tx.txid) m out) := by
  obtain ⟨c, saved, ⟨u4, u5, u12, u7, u13, u15, df⟩, fresh, row⟩ := now
  obtain ⟨_, _, _, stack, places, _, small, room⟩ := site
  have ⟨guard, guardFixed, _, _, _⟩ := host
  rw [leaves_top] at places
  replace stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448) := leaves_top ▸ stack
  change Places (user p) H (r 4 - 4440#64, 4448) (r 7) (r 2) m at places
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockMerkleRoot
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 128#64, 64)] heap mid ∧
    InsertSaved p fs r m mid ∧ readLE mid (r 4 - 128#64) 8 = 8515981#64 ∧
    readLE mid (r 4 - 88#64) 8 = c ∧
    readLE mid (r 4 - 88#64 + 8#64) 8 = c + BitVec.ofNat 64 (32 * txs.length) ∧
    readLE mid (r 4 - 88#64 + 16#64) 8 = c + BitVec.ofNat 64 (32 * txs.length))
    ⟨by region, ?_, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro mid ⟨stores, saved, ret, first, last, full⟩
  have gap := (fresh.apart places.stack).symm
  have low : Part (r 4 - 128#64, 64) (r 4 - 4440#64, 4448) := by region
  replace row := hashes_keep row stores (by simpa using gap.mono low)
  replace fresh := fresh.changes (changes_parts stores (by simpa using .inr low))
  clear stores low gap
  refine leads_known (known := fun w => w 4 = r 4 - 128#64 ∧ w 7 = r 7 ∧
    w 6 = r 4 - 88#64 ∧ w 2 = r 2 ∧ w 5 = r 7 ∧ Forward w)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro w ⟨w4, w7, w6, w2, w5, df⟩
  have top : w 4 - 4312#64 = r 4 - 4440#64 := by rw [w4, BitVec.sub_sub]; rfl
  have inside : Part (r 4 - 4440#64, 4320) (r 4 - 4440#64, 4448) := .head (by decide)
  have object : Part (r 4 - 88#64, 24) (r 4 - 4440#64, 4448) := by region
  have link : Canonical (readLE mid (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  have call := leads_leavesRoot (g := g) (xs := txs.map Tx.txid) (q := w) host saved.code cover
    fresh places link df (by rw [top]; region) (by rw [top]; exact inside) (by region) object
    (by rw [top]; region) small w7 w6 w2 (List.length_map _) row first last full room
  x_heap call with q out same keeps ⟨q0, d, size, done⟩
  rw [show r 4 + 18446744073709551528#64 = r 4 - 88#64 by x_fact] at keeps done
  have places' : Places (user p) H (r 4 - 4440#64, 4448) (callView w 10) (callView w 12) m := by
    change Places _ _ _ (w 7) (w 2) m
    rwa [w7, w2]
  have view : callView w 2 - 4320#64 = r 4 - 4440#64 := view_stack.trans top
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
      (gone : 0 < size → H.Release [(r 4 - 4440#64, 4448)] out fin d (32 * size))
      (none : size = 0 → fin = out) :
      Finished H (r 4 - 4440#64, 4448) (r 7) (r 2) txs.length (txs.map Tx.txid) m fin := by
    have := fresh.finish places' (by rw [view]; exact inside) object keeps done gone none
      .refl
    change Finished H _ (w 7) (w 2) _ _ m fin at this
    rwa [w7, w2] at this
  have held := fresh.held (a := r 4 - 4440#64) (k := 4448) places.stack done .refl
  clear ret frame same keeps first last full
  have code' := saved.code .blockMerkleRoot
  x_run code' 228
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
    have low : Part (r 4 + 18446744073709551488#64, 8) (r 4 - 4440#64, 4448) := by region
    have pushed (z : Word) :
        Changes [(r 4 - 4440#64, 4448)] out (storeLE 8 out (r 4 + 18446744073709551488#64) z) := by
      region
    have block (z : Word) :
        H.block (storeLE 8 out (r 4 + 18446744073709551488#64) z) d (32 * size) := by
      rwa [(Heap.same (pushed z) (by simpa using own)).2.1]
    have still (z : Word) :
        InsertSaved p fs r m (storeLE 8 out (r 4 + 18446744073709551488#64) z) := by
      refine saved.copied host (changes_frozen (p := user p) (pushed z)
        (by simpa using stack.write)) ?_
      exact changes_copy (rs := [(r 4 + 18446744073709551488#64, 8)]) (by region)
        (by simpa using by region)
    have mine (z : Word) :
        H.Owned (storeLE 8 out (r 4 + 18446744073709551488#64) z) (r 4 - 64#64) 72 := by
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
theorem txRootEnd {post : State → Prop} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448))
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 120#64) (u5 : u 5 = r 7)
    (df : Forward u)
    (next : ∀ q g, q 0 = r 7 → q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase + 228#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .blockMerkleRoot
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- `BlockMerkleRoot` stores the root and the flag of the model for the hashes of the
transactions. -/
theorem leads_txRoot (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : MerkleCover p lib H) (site : LeavesSite p H 4448 txs r m) :
    Leads p lib ⟨coreAMD64BlockMerkleRootBase, r, g, m, fs⟩
      (Handed H ⟨coreAMD64BlockMerkleRootBase, r, g, m, fs⟩
        [(r 7, 32), (r 2, flagSize (r 2)), (r 4 - 4440#64, 4448)] fun q heap => q 0 = r 7 ∧
          Finished H (r 4 - 4440#64, 4448) (r 7) (r 2) txs.length (txs.map Tx.txid) m heap) := by
  refine from_there (txRootFill host code cover.heaps site) fun u g mid now => ?_
  refine from_there (txRootCall host cover site now) fun u g heap ⟨saved, u4, u5, df, done⟩ => ?_
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4440#64, 4448) :=
    leaves_top ▸ site.view.stack
  exact txRootEnd host site.link stack saved u4 u5 df fun q g q0 top kept df =>
    handed_back rfl top kept df done.keeps ⟨q0, done⟩

end BtcLean.Impl.ISA.X86.Chain
