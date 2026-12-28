import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary

/-!
  # The median time past in btcd on RV64

  CalcPastMedianTime writes the times of the last eleven blocks to a new slice,
  sorts it and returns the element in the middle. It reads the blocks through
  the interface HeaderCtx.

  Checked claims:
  * `leads_medianTime`: the result is the median time past of the consensus
    model, also for a chain with fewer than eleven blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader} {n : Nat}
  {l : List BlockHeader}

/-- The address of an element of a slice of words. -/
theorem time_slot (d : Word) (i : Nat) :
    BitVec.ofNat 64 i <<< 3 + d = d + BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The loop stores the times from block `i` on. -/
private theorem leads_medianLoop {post : Btcd.RiscV.State → Prop} {u : Nat → Word} {heap : Memory}
    {d : Word} {k i c n : Nat} (left : 11 - i = n)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (tables : BtcdTables G S)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16)], c, m⟩ (r 2 + 18446744073709551544#64) G.deep
      [(d, 88), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)]
      [(d, 88), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)] [(d, 88)] k heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551544#64, 72))
    (slice : Owned G.p.readable G.p.writable 8 (d, 88))
    (clear : Away (d, 88) [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)])
    (top : u 2 = r 2 + 18446744073709551544#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551544#64) 8 = r 1)
    (start : readLE heap (r 2 + 18446744073709551608#64) 8 = d) (base : u 10 = d)
    (index : u 5 = BitVec.ofNat 64 i) (few : i ≤ 11) (in_ : i ≤ l.length)
    (chain : CtxAt G S (u 6) (u 7) (l.drop i))
    (times : signedWords heap d i = (l.take i).map fun h => (h.time.toNat : Int))
    (next : ∀ q heap', q 2 = r 2 + 18446744073709551544#64 → q 27 = G.thread →
      Linked G.p BtcdJumpsRV64.image heap' → Linked G.p BtcdHeaderRV64.image heap' →
      Now G S ⟨r 2, [(r 2 + 8#64, 16)], c, m⟩ (r 2 + 18446744073709551544#64) G.deep
        [(d, 88), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)]
        [(d, 88), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)] [(d, 88)] k heap' →
      readLE heap' (r 2 + 18446744073709551544#64) 8 = r 1 →
      readLE heap' (r 2 + 18446744073709551608#64) 8 = d → q 10 = d →
      readLE heap' (r 2 + 18446744073709551584#64) 8 = BitVec.ofNat 64 (min 11 l.length) →
      q 5 = BitVec.ofNat 64 (min 11 l.length) → q 8 = 11#64 →
      signedWords heap' d (min 11 l.length) = (l.take 11).map (fun h => (h.time.toNat : Int)) →
      Leads G.p G.lib ⟨0x2dd3f6#64, q, heap'⟩ post) :
    Leads G.p G.lib ⟨0x2dd3ea#64, u, heap⟩ post := by
  induction n generalizing i u heap with
  | zero =>
    obtain rfl : i = 11 := by omega
    have still := now.world.still
    have skirts := now.skirts
    have count : min 11 l.length = 11 := by omega
    rw [count] at next
    go_run 126
    refine next _ _ ?_ ?_ (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact top
    · exact thread
    · go_state
    · simp only [readMemory]
    · simp only [readMemory]
    · exact base
    · simp only [readMemory]
    · exact index
    · rfl
    · rw [signedWords_same (m := heap) (by decide) (by region)]
      exact times
  | succ n ih =>
    have still := now.world.still
    have skirts := now.skirts
    have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
    have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
    have method : readLE S.start 0x5edb60#64 8 = 0x2dd218#64 :=
      tables.blockNode.constant.read 56 8 0x2dd218 (by decide)
    have method' : readLE S.start 0x5edb50#64 8 = 0x2dd228#64 :=
      tables.blockNode.constant.read 40 8 0x2dd228 (by decide)
    have value : (BitVec.ofNat 64 i).toInt = i := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
      omega
    go_run
    rw [ite_eq_right (by rw [value]; omega)]
    go_run
    obtain ⟨at_, type⟩ := chain
    rcases rest : l.drop i with _ | ⟨h, more⟩
    · rw [rest] at type
      have done : i = l.length := by
        have := congrArg List.length rest
        rw [List.length_drop, List.length_nil] at this
        omega
      have count : min 11 l.length = i := by omega
      rw [count] at next
      rw [type, ite_eq_left rfl, ite_eq_left rfl]
      refine next _ _ ?_ ?_ (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact top
      · exact thread
      · go_state
      · simp only [readMemory]
      · simp only [readMemory]
      · exact base
      · simp only [readMemory]
      · exact index
      · rfl
      · rw [signedWords_same (m := heap) (by omega) (by region), times, done, List.take_length,
          List.take_of_length_le (by omega)]
    have inner : i < l.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at rest
      cases rest
    have after : l.drop (i + 1) = more := by rw [← List.drop_drop, rest]; rfl
    have before : l.take (i + 1) = l.take i ++ [h] := by
      rw [List.take_add, rest]
      rfl
    rw [rest] at at_ type
    rw [ite_eq_right (by cases ·)] at type
    rw [type, ite_eq_right (by decide)]
    have shown' := at_.1.shown
    have own' := at_.1.own
    have time := at_.1.time
    go_run 74
    rw [time_slot]
    go_run
    go_run
    go_call leads_nodeParent code with q heap' up
    go_run 114
    refine ih (i := i + 1) (by omega) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) ?_ ?_
    · go_state
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [readMemory]
    · simp only [readMemory]
    · rfl
    · exact (BitVec.ofNat_add _ _).symm
    · rw [after]
      exact up
    · have early : Apart (d + BitVec.ofNat 64 (8 * i), 8) (d, 8 * i) := fun x one two => by
        have one : (x - (d + BitVec.ofNat 64 (8 * i))).toNat < 8 := one
        have two : (x - d).toNat < 8 * i := two
        bv_omega
      rw [signedWords_succ, before, List.map_append,
        signedWords_same (m := heap) (by omega) (by region), times]
      simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_eq, List.map_cons,
        List.map_nil]
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; have := h.time.toNat_lt; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.time.toNat_lt; omega)]

set_option maxRecDepth 65536 in
/-- CalcPastMedianTime gets the last block of a chain. -/
theorem leads_medianTime (rt : Runtime G) (sort : SortLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdHeaderRV64.image m)
    (types : BtcdTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] [] (G.deep + 72) (3 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (chain : CtxAt G S (r 10) (r 11) (h :: l)) :
    Leads G.p G.lib ⟨btcdRV64MedianTimeBase, r, m⟩
      (Returned G ⟨btcdRV64MedianTimeBase, r, m⟩ [(r 2 + 8#64, 16)] (3 * G.fee + 176) fun q _ =>
        q 10 = 0#64 ∧ q 11 = BitVec.ofNat 64 (medianTimePast (h :: l) + epoch) ∧
          q 12 = localZone) := by
  have own : Within S.I (0x4b2320#64, 48) := types.int64.own
  have size : readLE S.start 0x4b2320#64 8 = 8#64 := types.int64.read 0 8 8 (by decide)
  go_start 72
  go_run
  go_call rt.makeSlice _ _ _ 8 11 11 8 with q heap ⟨fresh, slice, zeros⟩
  go_run 114
  have some := fresh.ne_zero (by decide)
  have off : Away (q 10, 88) [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16)] := by region
  refine leads_medianLoop (l := h :: l) (d := q 10) (i := 0) (k := 2 * G.fee)
    (c := 3 * G.fee + 176) (m := m) rfl (by assumption)
    (by assumption) tables ?_ frame slice off ?_ ?_ ?_ ?_ ?_ ?_ (Nat.zero_le _)
    (Nat.zero_le _) ?_ rfl ?_
  · go_state
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [readMemory]
  · simp only [readMemory]
  · rfl
  · rfl
  · exact chain
  intro q' heap' top thread jumps code now back start base index five eight times
  clear * - off rt sort types tables globals ready spill link frame slice some top thread jumps code
    now back start base index five eight times
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  generalize q 10 = d at *
  generalize count : min 11 (h :: l).length = n at *
  have pos : 0 < n := by
    rw [List.length_cons] at count
    omega
  have few : n ≤ 11 := by omega
  go_run
  have number : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [number, ite_eq_right (by omega)]
  go_run
  go_call sort.convSlice _ _ _ with q heap ⟨fresh, header, ptr, len, cap⟩
  go_run
  replace times := (signedWords_same (m := heap') (m' := heap) (by omega) (by region)).trans times
  go_call sort.sortTimes _ _ _ d n with u heap ⟨perm, order⟩
  · exact ⟨⟨slice.aligned, by have := slice.read.1; dsimp only at this ⊢; omega,
      fun j lt => slice.read.2 j (by dsimp only at lt; omega)⟩,
      by have := slice.write.1; dsimp only at this ⊢; omega,
      fun j lt => slice.write.2 j (by dsimp only at lt; omega)⟩
  go_run
  have half : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, number, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [half, number, ite_eq_right (by rw [BitVec.toNat_ofNat]; omega)]
  go_run 170
  rw [time_slot]
  have middle : readLE heap (d + BitVec.ofNat 64 (8 * (n / 2))) 8 =
      BitVec.ofNat 64 (medianTimePast (h :: l)) := by
    have size : (((h :: l).take medianTimeSpan).map fun h => h.time.toNat).length = n := by
      rw [List.length_map, List.length_take, ← count]
      rfl
    have found := median_sorted (values := ((h :: l).take medianTimeSpan).map fun h => h.time.toNat)
      (sorted := signedWords heap d n) (by simp [medianTimeSpan])
      (perm.trans (by rw [times, List.map_map]; rfl)) order
    rw [size, signedWords_get _ _ (by omega)] at found
    obtain ⟨header, _, eq⟩ := medianTimePast_mem (previous := h :: l) (by simp)
    have := header.time.toNat_lt
    apply BitVec.eq_of_toInt_eq
    rw [Option.some_inj.mp found, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have shown' := globals.zone_shown
  have own' := globals.zone_own
  have zone := globals.zone
  have home := ready.thread
  go_run
  go_return
  exact ⟨trivial, (BitVec.ofNat_add _ _).symm, trivial⟩

end BtcLean.Impl.ISA.RV64.Chain
