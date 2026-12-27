import BtcLean.Impl.ISA.RV64.Chain.BtcdMerkleBranches
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.StoreAt
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # Storing a root in the merkle store of btcd on RV64

  The method `add` joins the new hash with the roots of the full trees of the
  same size. At the end it appends the result to the slice of the roots, which
  may move to a new array. This module is about the end of the method.

  Checked claims:
  * `leads_addAppend`: the method returns with one more root and one more leaf.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The storage of the method `add`: its frame, the store, the array of the
roots and the place of its arguments. -/
structure AddRoom (G : Program) (a s d : Word) (cap : Nat) : Prop where
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (a + 18446744073709551456#64, 160)
  /-- The store. -/
  store : Owned G.p.readable G.p.writable 8 (s, 32)
  /-- The array. -/
  array : Owned G.p.readable G.p.writable 8 (d, 32 * cap)
  /-- The arguments. -/
  args : Owned G.p.readable G.p.writable 8 (a + 8#64, 40)
  /-- The frame meets no other range. -/
  frame_away : Away (a + 18446744073709551456#64, 160) [(s, 32), (d, 32 * cap), (a + 8#64, 40)]
  /-- The store does not. -/
  store_away : Away (s, 32) [(d, 32 * cap), (a + 8#64, 40)]
  /-- The array does not. -/
  array_away : Away (d, 32 * cap) [(a + 8#64, 40)]
  /-- The array is small. -/
  few : cap ≤ 1000

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {s d : Word}
  {cap n k cost : Nat} {roots : List Hash256} {y : Hash256} {writes new : List (Word × Nat)}
  {pc : Word} {out : (Nat → Word) → Memory → Prop}

/-- The ranges that the method uses. -/
abbrev merkleAddRanges (a s d : Word) (cap : Nat) : List (Word × Nat) :=
  [(a + 18446744073709551456#64, 160), (s, 32), (d, 32 * cap), (a + 8#64, 40)]

set_option maxRecDepth 65536 in
/-- The end of the method stores the new root behind the others. The method was
entered with the registers `u` and the memory `start`. -/
theorem leads_addPush (room : AddRoom G (u 2) s d cap)
    (code : Linked G.p BtcdMerkleRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551456#64) (G.deep + 104)
      (merkleAddRanges (u 2) s d cap) (merkleAddRanges (u 2) s d cap) new k m)
    (top : r 2 = u 2 + 18446744073709551456#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1)
    (self : r 10 = s) (len : r 11 = BitVec.ofNat 64 (roots.length + 1)) (at_ : r 6 = d)
    (value : Symbolic.Bytes m (u 2 + 18446744073709551575#64) y.bytes)
    (data : readLE m s 8 = d) (size : readLE m (s + 16#64) 8 = BitVec.ofNat 64 cap)
    (leaves : readLE m (s + 24#64) 8 = BitVec.ofNat 64 n) (old : Roots m d roots)
    (fit : roots.length < cap)
    (result : ∀ q heap, (∀ r ∈ new, Fresh G start heap [] r) →
      StoreAt heap s d cap (n + 1) (y :: roots) → out q heap) :
    Leads G.p G.lib ⟨0x2ea99e#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  unfold merkleAddRanges at now
  obtain ⟨frame, store, array, args, fa, sa, aa, few⟩ := room
  have still := now.world.still
  have skirts := now.skirts
  have part := slot_part (d := d) fit (by omega)
  have place := slot_owned array fit
  have free : Away (d + BitVec.ofNat 64 (32 * roots.length), 32)
      [(u 2 + 18446744073709551456#64, 160), (s, 32), (u 2 + 8#64, 40)] :=
    away_cons (apart_parts' (fa _ (.tail _ (.head _))) part .refl)
      (away_cons (apart_parts' (sa _ (.head _)) part .refl)
        (away_cons (apart_parts (aa _ (.head _)) part .refl) away_nil))
  have below := slot_apart (d := d) (i := roots.length) (by omega)
  have word := slot_word d roots.length
  go_run 554
  rw [word]
  generalize place_eq : d + BitVec.ofNat 64 (32 * roots.length) = e at part place free below ⊢
  go_copy heap
  have old' : Roots (Btcd.RiscV.storeLE 8 m (s + 8#64) (BitVec.ofNat 64 (roots.length + 1))) d
      roots := old.same (n := 32 * cap) (by omega) (by omega) (by region)
  have kept : Same (d, 32 * roots.length)
      (Btcd.RiscV.storeLE 8 m (s + 8#64) (BitVec.ofNat 64 (roots.length + 1))) heap :=
    same_changes (fun _ _ => rfl) changes (away_cons (fun x one two => below x two one) away_nil)
  replace value := (value.same (heap := Btcd.RiscV.storeLE 8 m (s + 8#64)
    (BitVec.ofNat 64 (roots.length + 1))) y.length_val (by region)).copy y.length_val.le copy
  have mine : Roots heap d (y :: roots) :=
    ⟨by rwa [place_eq], old'.same le_rfl (by omega) kept⟩
  replace changes := changes.parts (qs := [(d, 32 * cap)]) fun u mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ part⟩
  clear copy value below kept old'
  go_run
  go_return
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [readMemory]
  · simp only [readMemory, List.length_cons]
  · simp only [readMemory]
  · simp only [readMemory, BitVec.ofNat_add]
  · exact mine.same (n := 32 * cap) (by rw [List.length_cons]; omega) (by omega) (by region)

/-- The array of the store behind the method. It has moved if there was no room
for `len` roots. -/
def Moved (G : Program) (start heap : Memory) (d : Word) (cap len : Nat) (d' : Word) (cap' : Nat) :
    Prop :=
  (d' = d ∧ cap' = cap ∧ len ≤ cap) ∨ (cap < len ∧ len ≤ cap' ∧ cap' ≤ 1000 ∧
    Fresh G start heap [] (d', 32 * cap') ∧ Owned G.p.readable G.p.writable 8 (d', 32 * cap'))

/-- The cost of the move to a new array. -/
def moveCost (G : Program) (cap len : Nat) : Nat :=
  if cap < len then G.fee + 4 * (32 * len) else 0

set_option maxRecDepth 65536 in
/-- The method appends the new root to the slice. -/
theorem leads_addAppend (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (room : AddRoom G (u 2) s d cap)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551456#64) (G.deep + 104)
      (merkleAddRanges (u 2) s d cap) (merkleAddRanges (u 2) s d cap) [] k m)
    (top : r 2 = u 2 + 18446744073709551456#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1)
    (own : readLE m (u 2 + 40#64) 8 = s) (self : r 10 = s)
    (value : Symbolic.Bytes m (u 2 + 18446744073709551575#64) y.bytes)
    (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap) (few : roots.length < 64)
    (enough : moveCost G cap (roots.length + 1) ≤ k)
    (result : ∀ q heap d' cap', Moved G start heap d cap (roots.length + 1) d' cap' →
      StoreAt heap s d' cap' (n + 1) (y :: roots) → out q heap) :
    Leads G.p G.lib ⟨0x2ea952#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  have whole := room
  obtain ⟨frame, store, array, args, fa, sa, aa, small⟩ := room
  obtain ⟨data, len, size, leaves, roots'⟩ := at_
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  go_run
  rw [← BitVec.ofNat_add]
  have fits : (BitVec.ofNat 64 (roots.length + 1)).toNat ≤ (BitVec.ofNat 64 cap).toNat ↔
      roots.length + 1 ≤ cap := by
    simp only [BitVec.toNat_ofNat]
    omega
  by_cases more : roots.length + 1 ≤ cap
  · rw [ite_eq_left (fits.mpr more)]
    exact leads_addPush whole code now
      (by tx_fact) (by tx_fact) thread' link back (by tx_fact) (by tx_fact) (by tx_fact) value data
      size leaves roots' more fun q heap _ store =>
        result q heap d cap (.inl ⟨rfl, rfl, more⟩) store
  rw [ite_eq_right (fits.not.mpr more)]
  rw [moveCost, ite_eq_left (by omega)] at enough
  obtain rfl : cap = roots.length := by omega
  have type : Within S.I (0x4e33c0#64, 48) := types.hash.own
  have width : readLE S.start 0x4e33c0#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  unfold merkleAddRanges at now
  go_run
  go_call msg.growSlice _ _ _ 32 roots.length 1 roots.length 8 with q heap
    ⟨cap', more', few', len', size', new, mine, copy⟩
  replace roots' := roots'.copy le_rfl copy
  clear copy
  go_run
  go_meet 0x2ea996 [5, 10, 11] with v heap
  go_run 534
  refine leads_addPush (new := [(q 10, 32 * cap')]) (k := 0)
    ⟨frame, store, mine, args, by region, by region, by region, by omega⟩ code (by go_state)
    (by tx_fact) (by tx_fact) thread' link (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (value.same y.length_val (by region)) (by tx_fact) (by tx_fact) (by tx_fact)
    (roots'.same (n := 32 * cap') (by omega) (by omega) (by region)) more' fun v heap made store =>
      result v heap _ _ (.inr ⟨by omega, more', by omega, made _ (.head _), mine⟩) store

end BtcLean.Impl.ISA.RV64.Chain
