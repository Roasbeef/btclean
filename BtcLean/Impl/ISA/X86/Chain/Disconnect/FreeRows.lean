import BtcLean.Impl.ISA.X86.Chain.Disconnect.FreeScripts

/-!
# The rows of the undo data

The destructor of the undo data goes through the transactions. For each it frees the scripts of the
spent coins and deletes the block of these coins.

Checked claims:

* `same_offset`: the offset of a record tells its number.
* `leads_freeRows`: the loop over the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (copy_slice part_slice taken_part undoBlocks UndoHead)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {r : Nat → Word} {F₀ F : List (Word × Nat)} {cap k : Nat} {rows : List UndoRow}
  {m₀ m₁ m : Memory} {post : State → Prop}

/-- The blocks of the first `k` transactions. -/
def firstRows (rows : List UndoRow) (k : Nat) : List (Word × Nat) :=
  (rows.take k).flatMap fun row => undoBlocks row.coins ++ [(row.data, 48 * row.cap)]

/-- One more transaction. -/
private theorem firstRows_succ (lt : k < rows.length) : firstRows rows (k + 1) =
    firstRows rows k ++ undoBlocks rows[k].coins ++ [(rows[k].data, 48 * rows[k].cap)] := by
  unfold firstRows
  rw [List.take_succ_eq_append_getElem lt, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc]

/-- The blocks around those of the transaction `k`. -/
private theorem order_split (lt : k < rows.length) : destroyOrder b cap rows =
    firstRows rows k ++ undoBlocks rows[k].coins ++ (rows[k].data, 48 * rows[k].cap) ::
      ((rows.drop (k + 1)).flatMap (fun row => undoBlocks row.coins ++
        [(row.data, 48 * row.cap)]) ++ [(b, 24 * cap)]) := by
  have parts : rows.take k ++ rows[k] :: rows.drop (k + 1) = rows := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  unfold destroyOrder firstRows
  conv_lhs => rw [← parts]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- A header can be read. -/
private theorem row_shown (own : Owned (reads p) (writes p) 8 (b, 24 * cap))
    (wrap : b.toNat + 24 * cap < 2 ^ 64) (lt : k < cap) :
    Shown (reads p) 8 (b + BitVec.ofNat 64 (24 * k), 24) := by
  have whole : Shown (reads p) 8 (b, 24 * cap) := by region
  have aligned := whole.1
  refine ⟨?_, whole.2.field (24 * k) 24 (by omega)⟩
  dsimp only at aligned ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * k) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat + 24 * k) (by omega)]
  omega

/-- The offset of a record tells its number. -/
theorem same_offset {i n w : Nat} (some : 0 < w) (small : w * n < 2 ^ 64) (le : i ≤ n)
    (eq : b + BitVec.ofNat 64 (w * i) = b + BitVec.ofNat 64 (w * n)) : i = n := by
  rw [BitVec.add_right_inj] at eq
  have low (k : Nat) (lt : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have same := congrArg BitVec.toNat eq
  rw [low (w * n) small, low (w * i) (lt_of_le_of_lt (Nat.mul_le_mul_left w le) small)] at same
  exact Nat.eq_of_mul_eq_mul_left some same

set_option maxRecDepth 65536 in
/-- The function deletes the block of the coins of the transaction `k`. -/
private theorem leads_deleteRow (host : Host p lib fs)
    (cover : lib.Covers (heapLibrary (native H))) (code : Linked p CoreDisconnectAMD64.image m)
    (ground : Ground p H r F₀ m₀) (taken : H.Owned m (r 4 - 66072#64) 66080)
    (away : ∀ x ∈ destroyOrder b cap rows, Apart x (r 4 - 66072#64, 66080))
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F (fun k _ => k < 0) m) (lt : k < rows.length)
    {u : Nat → Word} {f : Flags} {heap : Memory}
    (freed : Freed H [calleeStack r] F (firstRows rows k ++ undoBlocks rows[k].coins) m heap)
    (head : UndoHead (b + BitVec.ofNat 64 (24 * k)) rows[k].data rows[k].cap
      rows[k].coins.length heap)
    (u3 : u 3 = rows[k].data) (u12 : u 12 = b + BitVec.ofNat 64 (24 * k))
    (u13 : u 13 = b + BitVec.ofNat 64 (24 * rows.length)) (u4 : u 4 = r 4 - 456#64)
    (df : Forward u)
    (next : ∀ q g out, Freed H [calleeStack r] F (firstRows rows (k + 1)) m out →
      q 4 = r 4 - 456#64 → Keeps [5, 13, 15] q u → q 12 = b + BitVec.ofNat 64 (24 * (k + 1)) →
      Forward q → Leads p lib ⟨if b + BitVec.ofNat 64 (24 * rows.length) =
        b + BitVec.ofNat 64 (24 * (k + 1)) then 4159379#64 else 4159296#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1141#64, u, f, heap, fs⟩ post := by
  have mem := List.getElem_mem lt
  have stack := ground.stack
  unfold disconnectStack at stack
  have fit := was.fit
  have row := row_shown was.own was.wrap (k := k) (by omega)
  obtain ⟨first, -, limit⟩ := head
  have gaps := was.gaps.perm (destroyOrder_perm b cap rows).symm fun h => h.symm
  rw [order_split lt] at gaps away
  have code' := (code.frozen freed.same) .disconnectBlock
  have nonzero := (was.coins _ mem).nonzero
  have some := (was.coins _ mem).some
  have wrap := (was.coins _ mem).wrap
  have now := freed.owned taken fun x hit => away x (List.mem_append_left _ hit)
  x_run code'
  rw [ite_eq_right nonzero]
  x_run code'
  have changes : Changes [(r 4 - 464#64, 8)] heap (Btcd.RiscV.storeLE 8 heap
      (r 4 + 18446744073709551152#64) 4159370#64) := by region
  have back : readLE (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551152#64) 4159370#64)
      (r 4 + 18446744073709551152#64) 8 = 4159370#64 := by x_fact
  refine leads_deleteVector (n := 48 * rows[k].cap) host cover ground now freed changes ?_ df ?_
    (freed.block (by omega) nonzero (undo.blocks _ mem)
      fun x hit => (List.pairwise_append.mp gaps).2.2 x hit _ (.head _)) (by omega) ?_ (by omega)
    (undo.off _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))) ?_
  · simp only [↓readPut]
    bv_omega
  · simp only [↓readPut]
    rw [back, canonical_literal (by decide)]
    trivial
  · simp only [↓readPut]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · intro q g' out q4 kept qdf freed'
    simp only [↓readPut] at freed' ⊢
    rw [back]
    rw [← firstRows_succ lt] at freed'
    have q12 : q 12 = b + BitVec.ofNat 64 (24 * k) := (kept 12 (by decide)).trans u12
    have q13 : q 13 = b + BitVec.ofNat 64 (24 * rows.length) := (kept 13 (by decide)).trans u13
    have code'' := (code.frozen freed'.same) .disconnectBlock
    x_run code''
    have advance : b + (BitVec.ofNat 64 (24 * k) + 24#64) =
        b + BitVec.ofNat 64 (24 * (k + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [advance]
    refine next _ _ out freed' q4 (fun i hit => ?_) rfl qdf
    have hit' := hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
    rcases hit' with rfl | rfl | rfl
    · exact kept 5 (by decide)
    · exact kept 13 (by decide)
    · exact kept 15 (by decide)

set_option maxRecDepth 65536 in
/-- The loop over the transactions, from the transaction `k` on. -/
theorem leads_freeRows (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m) (ground : Ground p H r F₀ m₀)
    (taken : H.Owned m (r 4 - 66072#64) 66080)
    (away : ∀ x ∈ destroyOrder b cap rows, Apart x (r 4 - 66072#64, 66080))
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F (fun k _ => k < 0) m) :
    ∀ n k, k + n = rows.length → 0 < n → ∀ {u : Nat → Word} {f : Flags} {heap : Memory},
      Freed H [calleeStack r] F (firstRows rows k) m heap → u 12 = b + BitVec.ofNat 64 (24 * k) →
      u 13 = b + BitVec.ofNat 64 (24 * rows.length) → u 4 = r 4 - 456#64 → Forward u →
      (∀ q g out, Freed H [calleeStack r] F (firstRows rows rows.length) m out →
        q 4 = r 4 - 456#64 → Keeps [5, 15] q u → Forward q →
        Leads p lib ⟨coreAMD64DisconnectBlockBase + 1171#64, q, g, out, fs⟩ post) →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1088#64, u, f, heap, fs⟩ post := by
  intro n
  induction n with
  | zero => exact fun k _ pos => absurd pos (lt_irrefl 0)
  | succ n step =>
  intro k count _ u f heap freed u12 u13 u4 df next
  have lt : k < rows.length := by omega
  have mem := List.getElem_mem lt
  have fit := was.fit
  have vwrap := was.wrap
  have data := was.coins _ mem
  have rowFit := data.fit
  have rowWrap := data.wrap
  have row := row_shown was.own was.wrap (k := k) (by omega)
  have gaps := was.gaps.perm (destroyOrder_perm b cap rows).symm fun h => h.symm
  have headKept : ∀ {pre : List (Word × Nat)} {out : Memory}, Freed H [calleeStack r] F pre m out →
      (∀ x ∈ pre, x ∈ firstRows rows k ++ undoBlocks rows[k].coins) →
      UndoHead (b + BitVec.ofNat 64 (24 * k)) rows[k].data rows[k].cap rows[k].coins.length
        out := by
    intro pre out now early
    have inside : Part (b + BitVec.ofNat 64 (24 * k), 24) (b, 24 * cap) := part_slice (by omega)
    refine (undo.headers k lt).copied (now.copy (taken_part (Heap.block_owned undo.live) inside)
      (fun x hit => ?_) fun q hit => ?_)
    · rw [order_split lt] at gaps
      exact ((List.pairwise_append.mp gaps).2.2 x (early x hit) (b, 24 * cap)
        (by simp)).mono_right inside
    · obtain rfl := List.mem_singleton.mp hit
      have small : Part (calleeStack r) (r 4 - 66072#64, 66080) := by unfold calleeStack; region
      exact ((away (b, 24 * cap) (by simp [destroyOrder])).symm.mono small).mono_right inside
  have head := headKept freed fun x hit => List.mem_append_left _ hit
  obtain ⟨first, last, -⟩ := id head
  have code' := (code.frozen freed.same) .disconnectBlock
  have after : ∀ {q : Nat → Word} {g : Flags} {out : Memory},
      Freed H [calleeStack r] F (firstRows rows k ++ undoBlocks rows[k].coins) m out →
      q 3 = rows[k].data → q 4 = r 4 - 456#64 → Keeps [5, 12, 13, 15] q u → Forward q →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1141#64, q, g, out, fs⟩ post := by
    intro q g out freed' q3 q4 kept qdf
    refine leads_deleteRow host cover code ground taken away was undo lt freed'
      (headKept freed' fun x hit => hit) q3 ((kept 12 (by decide)).trans u12)
      ((kept 13 (by decide)).trans u13) q4 qdf fun q' g' out' done q4' kept' q12 qdf' => ?_
    refine leads_branch (fun yes => ?_) fun no => ?_
    · have all : k + 1 = rows.length :=
        same_offset (by decide) (by omega) (by omega) yes.symm
      rw [all] at done
      refine next q' g' out' done q4' (fun i hit => ?_) qdf'
      have hit' := hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
      rcases hit' with rfl | rfl
      · exact (kept' 5 (by decide)).trans (kept 5 (by decide))
      · exact (kept' 15 (by decide)).trans (kept 15 (by decide))
    · have more : k + 1 ≠ rows.length := fun eq => no (by rw [eq])
      refine step (k + 1) (by omega) (by omega) done q12
        ((kept' 13 (by decide)).trans ((kept 13 (by decide)).trans u13)) q4' qdf'
        fun q'' g'' out'' done' top kept'' => next q'' g'' out'' done' top fun i hit =>
          (kept'' i hit).trans ?_
      have hit' := hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
      rcases hit' with rfl | rfl
      · exact (kept' 5 (by decide)).trans (kept 5 (by decide))
      · exact (kept' 15 (by decide)).trans (kept 15 (by decide))
  x_run code' 1113
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have none : rows[k].coins = [] := by
      have := same_offset (b := rows[k].data) (w := 48) (i := 0) (n := rows[k].coins.length)
        (by decide) (by omega) (by omega) ((BitVec.add_zero _).trans yes.symm)
      exact List.length_eq_zero_iff.mp this.symm
    x_run code' 1141
    refine after ?_ rfl u4 (by x_fact) df
    rw [none]
    exact freed.skip _
  · have some : 0 < rows[k].coins.length := Nat.pos_of_ne_zero fun zero => no (by
      rw [zero]
      exact BitVec.add_zero _)
    rw [order_split lt] at gaps
    refine leads_freeScripts (F := F) (n := rows[k].coins.length) (j := 0) host cover code ground
      taken
      (fun x hit => away x (order_split (cap := cap) (b := b) lt ▸ hit)) gaps
      (undo.blocks _ mem) data.own rowWrap rowFit ?_ ?_ (Nat.zero_add _) some ?_ ?_ rfl u4 df ?_
    · intro x hit
      obtain ⟨c, inside, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨j, more, rfl⟩ := List.getElem_of_mem inside
      exact (data.rows j more).valid x hit
    · exact fun j more => undo.moved k lt j more (Nat.not_lt_zero k)
    · exact freed.skip _
    · exact (BitVec.add_zero _).symm
    · intro q g out freed' q4 kept qdf
      have q12 : q 12 = b + BitVec.ofNat 64 (24 * k) := (kept 12 (by decide)).trans u12
      obtain ⟨first', -, -⟩ := headKept freed' fun x hit => hit
      have code'' := (code.frozen freed'.same) .disconnectBlock
      x_run code'' 1141
      refine after freed' rfl q4 (fun i hit => ?_) qdf
      have hit' := hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
      rcases hit' with rfl | rfl | rfl | rfl <;> exact kept _ (by decide)

end BtcLean.Impl.ISA.X86.Chain
