import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Disconnect.FreedCalls

/-!
# The scripts of the undo data

The destructor of the undo data goes through the coins of a transaction. It frees each script that
has its own block and that the view did not take.

Checked claims:

* `leads_freeScripts`: the loop over the coins of a transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinLeft coinBlock copy_slice mem_block part_slice taken_part
  undoBlocks)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs data : Word}
  {r : Nat → Word} {F₀ F : List (Word × Nat)} {cap : Nat} {coins : List (Coin × Word)}
  {before after : List (Word × Nat)} {m₀ m : Memory} {post : State → Prop}

/-- The blocks of the coins around the coin `j`. -/
private theorem blocks_split {j : Nat} (lt : j < coins.length) :
    undoBlocks coins = undoBlocks (coins.take j) ++
      (coinBlock coins[j].2 coins[j].1 ++ undoBlocks (coins.drop (j + 1))) := by
  have parts : coins.take j ++ coins[j] :: coins.drop (j + 1) = coins := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  unfold undoBlocks
  conv_lhs => rw [← parts]
  rw [List.flatMap_append, List.flatMap_cons]

/-- A coin can be read. -/
private theorem slot_shown {j : Nat} (own : Owned (reads p) (writes p) 8 (data, 48 * cap))
    (wrap : data.toNat + 48 * cap < 2 ^ 64) (lt : j < cap) :
    Shown (reads p) 8 (data + BitVec.ofNat 64 (48 * j), 48) := by
  have whole : Shown (reads p) 8 (data, 48 * cap) := by region
  have aligned := whole.1
  refine ⟨?_, whole.2.field (48 * j) 48 (by omega)⟩
  dsimp only at aligned ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 48 * j) (by omega),
    Nat.mod_eq_of_lt (a := data.toNat + 48 * j) (by omega)]
  omega

/-- The end of the coins has its own address. -/
private theorem at_end {i n : Nat} (small : 48 * n < 2 ^ 64) (le : i ≤ n)
    (eq : data + BitVec.ofNat 64 (48 * n) = data + BitVec.ofNat 64 (48 * i)) : i = n := by
  rw [BitVec.add_right_inj] at eq
  have low (k : Nat) (lt : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have same := congrArg BitVec.toNat eq
  rw [low (48 * n) small, low (48 * i) (by omega)] at same
  omega

set_option maxRecDepth 65536 in
/-- The loop over the coins, from the coin `j` on. -/
theorem leads_freeScripts (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m) (ground : Ground p H r F₀ m₀)
    (taken : H.Owned m (r 4 - 66072#64) 66080)
    (away : ∀ x ∈ before ++ undoBlocks coins ++ (data, 48 * cap) :: after,
      Apart x (r 4 - 66072#64, 66080))
    (gaps : (before ++ undoBlocks coins ++ (data, 48 * cap) :: after).Pairwise Apart)
    (live : H.block m data (48 * cap))
    (own : Owned (reads p) (writes p) 8 (data, 48 * cap)) (wrap : data.toNat + 48 * cap < 2 ^ 64)
    (fit : coins.length ≤ cap)
    (valid : ∀ x ∈ undoBlocks coins, x.1 ≠ 0#64)
    (left : ∀ j, ∀ lt : j < coins.length,
      CoinLeft H (data + BitVec.ofNat 64 (48 * j)) coins[j].1 coins[j].2 F m) :
    ∀ n j, j + n = coins.length → 0 < n → ∀ {u : Nat → Word} {f : Flags} {heap : Memory},
      Freed H [calleeStack r] F (before ++ undoBlocks (coins.take j)) m heap →
      u 3 = data + BitVec.ofNat 64 (48 * j) →
      u 14 = data + BitVec.ofNat 64 (48 * coins.length) → u 4 = r 4 - 456#64 → Forward u →
      (∀ q g out, Freed H [calleeStack r] F (before ++ undoBlocks coins) m out →
        q 4 = r 4 - 456#64 → Keeps [5, 12, 13, 15] q u → Forward q →
        Leads p lib ⟨coreAMD64DisconnectBlockBase + 1137#64, q, g, out, fs⟩ post) →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1113#64, u, f, heap, fs⟩ post := by
  intro n
  induction n with
  | zero => exact fun j _ pos => absurd pos (lt_irrefl 0)
  | succ n step =>
  intro j count _ u f heap freed u3 u14 u4 df next
  have lt : j < coins.length := by omega
  have split : undoBlocks (coins.take (j + 1)) =
      undoBlocks (coins.take j) ++ coinBlock coins[j].2 coins[j].1 := by
    unfold undoBlocks
    rw [List.take_succ_eq_append_getElem lt, List.flatMap_append, List.flatMap_singleton]
  have prefixed : ∀ i, ∀ x ∈ before ++ undoBlocks (coins.take i),
      x ∈ before ++ undoBlocks coins := fun i x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · obtain ⟨c, inside, mem⟩ := List.mem_flatMap.mp mem
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_of_mem_take inside, mem⟩)
  have slotPart : Part (data + BitVec.ofNat 64 (48 * j), 48) (data, 48 * cap) :=
    part_slice (by omega)
  have slotOff : ∀ x ∈ before ++ undoBlocks (coins.take j),
      Apart x (data + BitVec.ofNat 64 (48 * j), 48) := fun x mem =>
    ((List.pairwise_append.mp gaps).2.2 x (prefixed j x mem) _ (.head _)).mono_right slotPart
  have stack := ground.stack
  unfold disconnectStack at stack
  have dataOwn : H.Owned m data (48 * cap) := Heap.block_owned live
  have copy := freed.copy (taken_part dataOwn slotPart) slotOff (by
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    have : Part (calleeStack r) (r 4 - 66072#64, 66080) := by unfold calleeStack; region
    exact ((away (data, 48 * cap) (by simp)).symm.mono this).mono_right slotPart)
  have size : readLE heap (data + BitVec.ofNat 64 (48 * j) + 36#64) 4 =
      readLE m (data + BitVec.ofNat 64 (48 * j) + 36#64) 4 :=
    read_copied (copy_slice copy (o := 36) (k := 4) (by omega))
  have pointer : readLE heap (data + BitVec.ofNat 64 (48 * j) + 8#64) 8 =
      readLE m (data + BitVec.ofNat 64 (48 * j) + 8#64) 8 :=
    read_copied (copy_slice copy (o := 8) (k := 8) (by omega))
  have slot : Shown (reads p) 8 (data + BitVec.ofNat 64 (48 * j), 48) :=
    slot_shown own wrap (by omega)
  have code' := (code.frozen freed.same) .disconnectBlock
  have now := freed.owned taken fun x mem => away x (by
    have := prefixed j x mem
    simp only [List.mem_append] at this ⊢
    exact .inl this)
  have onward : ∀ q g out, Freed H [calleeStack r] F (before ++ undoBlocks (coins.take (j + 1)))
      m out → q 3 = data + BitVec.ofNat 64 (48 * (j + 1)) → q 4 = r 4 - 456#64 →
      Keeps [5, 12, 13, 14, 15] q u → Forward q →
      Leads p lib ⟨if data + BitVec.ofNat 64 (48 * coins.length) =
        data + BitVec.ofNat 64 (48 * (j + 1)) then 4159345#64 else 4159321#64, q, g, out, fs⟩
        post := by
    intro q g out freed' q3 q4 kept qdf
    refine leads_branch (fun yes => ?_) fun no => ?_
    · have last : j + 1 = coins.length := at_end (by omega) (by omega) yes
      rw [last, List.take_length] at freed'
      exact next q g out freed' q4 (fun i mem => kept i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega)) qdf
    · have more : j + 1 ≠ coins.length := fun eq => no (by rw [eq])
      refine step (j + 1) (by omega) (by omega) freed' q3 ((kept 14 (by decide)).trans u14) q4 qdf
        fun q' g' out' freed'' q4' kept' => next q' g' out' freed'' q4' fun i mem =>
          (kept' i mem).trans (kept i ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
  have advance : data + (BitVec.ofNat 64 (48 * j) + 48#64) =
      data + BitVec.ofNat 64 (48 * (j + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have low (k : Nat) (lt : k < 2 ^ 31) :
      (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (b := 2 ^ 64)
      (by omega), Nat.mod_eq_of_lt (by omega)]
  have freedSkip := freed.skip (coinBlock coins[j].2 coins[j].1)
  rw [List.append_assoc, ← split] at freedSkip
  rcases left j lt with ⟨k, le, eq⟩ | ⟨k, small, long, eq, g, mem, ptr, blockLive, off⟩
  · have eq' := size.trans eq
    x_run code'
    rw [low k (by omega), ite_eq_left le]
    x_run code'
    rw [advance]
    exact onward _ _ heap freedSkip rfl u4 (by x_fact) df
  · have eq' := size.trans eq
    have ptr' := pointer.trans ptr
    x_run code'
    rw [low k small, ite_eq_right (by omega)]
    x_run code'
    rw [advance]
    have changes : Changes [(r 4 - 464#64, 8)] heap (Btcd.RiscV.storeLE 8 heap
        (r 4 + 18446744073709551152#64) 4159340#64) := by region
    have back : readLE (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551152#64) 4159340#64)
        (r 4 + 18446744073709551152#64) 8 = 4159340#64 := by x_fact
    have block := mem_block.mp mem
    have inside : g ∈ undoBlocks coins :=
      List.mem_flatMap.mpr ⟨coins[j], List.getElem_mem lt, mem⟩
    have gone : ∀ x ∈ before ++ undoBlocks (coins.take j), Apart x g := by
      have pairs := (List.pairwise_append.mp gaps).1
      rw [blocks_split lt, ← List.append_assoc] at pairs
      exact fun x hit => (List.pairwise_append.mp pairs).2.2 x hit g
        (List.mem_append_left _ mem)
    have pos : 0 < g.2 := by
      rw [block.2]
      exact lt_trans (by decide) block.1
    have single : coinBlock coins[j].2 coins[j].1 = [g] := by
      rw [block.2]
      exact ite_eq_right (by omega)
    refine leads_freeScript host cover ground now freed changes ?_ ?_ ?_
      (freed.block pos (valid g inside) blockLive gone) pos off ?_
    · simp only [↓readPut]
      bv_omega
    · exact df
    · simp only [↓readPut]
      rw [back, canonical_literal (by decide)]
      trivial
    · intro q g' out q4 kept qdf freed'
      simp only [↓readPut] at freed' ⊢
      rw [back]
      rw [List.append_assoc, ← single, ← split] at freed'
      have q3 : q 3 = data + BitVec.ofNat 64 (48 * (j + 1)) := kept 3 (by decide)
      have q14 : q 14 = data + BitVec.ofNat 64 (48 * coins.length) :=
        (kept 14 (by decide)).trans u14
      have code'' := (code.frozen freed'.same) .disconnectBlock
      x_run code''
      refine onward q _ out freed' q3 q4 (fun i mem => ?_) qdf
      have mem' := mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
      rw [kept i (by simp only [saved, List.mem_cons, List.not_mem_nil, or_false]; omega)]
      rcases mem' with rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Chain
