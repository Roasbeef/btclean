import BtcLean.Impl.ISA.RV64.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.SortLibrary

/-!
  # The median time past in btcd on x86-64

  CalcPastMedianTime writes the times of the last eleven blocks to a new slice,
  sorts it and returns the element in the middle. It reads the blocks through
  the interface HeaderCtx.

  Checked claims:
  * `leads_medianTime`: the result is the median time past of the consensus
    model, also for a chain with fewer than eleven blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (median_sorted signedWords signedWords_same signedWords_succ signedWords_get Given Now epoch)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader} {n : Nat}
  {l : List BlockHeader} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop stores the times from block `i` on. -/
private theorem leads_medianLoop {post : State → Prop} {u : Nat → Word} {heap : Memory}
    {d : Word} {k i c n : Nat} (left : 11 - i = n)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (tables : BtcdTables G S)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16)], c, m⟩ (r 4 + 18446744073709551544#64) G.deep
      [(d, 88), (r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 16)]
      [(d, 88), (r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 16), (r 4, 8)] [(d, 88)] k heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 72) c)
    (slice : Owned (reads G.p) (writes G.p) 8 (d, 88))
    (mid : Midway G 64 r m u heap)
    (start : readLE heap (r 4 + 18446744073709551600#64) 8 = d) (base : u 0 = d)
    (index : u 1 = BitVec.ofNat 64 i) (few : i ≤ 11) (in_ : i ≤ l.length)
    (chain : CtxAt G S (u 2) (u 3) (l.drop i))
    (times : signedWords heap d i = (l.take i).map fun h => (h.time.toNat : Int))
    (next : ∀ q g heap', Midway G 64 r m q heap' →
      Linked G.p BtcdHeaderAMD64.image heap' →
      Now G.base S ⟨r 4, [(r 4 + 8#64, 16)], c, m⟩ (r 4 + 18446744073709551544#64) G.deep
        [(d, 88), (r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 16)]
        [(d, 88), (r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 16), (r 4, 8)] [(d, 88)] k
        heap' →
      readLE heap' (r 4 + 18446744073709551600#64) 8 = d → q 0 = d →
      readLE heap' (r 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 (min 11 l.length) →
      q 1 = BitVec.ofNat 64 (min 11 l.length) →
      signedWords heap' d (min 11 l.length) = (l.take 11).map (fun h => (h.time.toNat : Int)) →
      Leads G.p G.lib ⟨0x7a293a#64, q, g, heap', fs⟩ post) :
    Leads G.p G.lib ⟨0x7a2924#64, u, f, heap, fs⟩ post := by
  induction n generalizing i u f heap with
  | zero =>
    obtain rfl : i = 11 := by omega
    have count : min 11 l.length = 11 := by omega
    rw [count] at next
    xgo_resume 64
    xgo_run 154
    refine next _ _ _ ?_ (by assumption) ?_ ?_ base ?_ index ?_
    · xgo_midway
    · go_state
    · simp only [readMemory]
    · simp only [readMemory]
    · rw [signedWords_same (m := heap) (by decide) (by region)]
      exact times
  | succ n ih =>
    have shown : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
    have own : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
    have method : readLE S.start 0xb04f18#64 8 = 0x7a2740#64 :=
      tables.blockNode.constant.read 56 8 0x7a2740 (by decide)
    have method' : readLE S.start 0xb04f08#64 8 = 0x7a2760#64 :=
      tables.blockNode.constant.read 40 8 0x7a2760 (by decide)
    have value : (BitVec.ofNat 64 i).toInt = i := toInt_small (by omega)
    xgo_resume 64
    xgo_run
    rw [ite_eq_right (by rw [value]; omega)]
    xgo_run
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
      xgo_run
      rw [ite_eq_right (by rw [toNat_small (by omega)]; omega)]
      refine next _ _ _ ?_ (by assumption) ?_ ?_ base ?_ index ?_
      · xgo_midway
      · go_state
      · simp only [readMemory]
      · simp only [readMemory]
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
    have shown' : Shown (reads G.p) 8 (u 3, 120) := at_.1.shown
    have own' := at_.1.own
    have time := at_.1.time
    xgo_run
    xgo_run
    xgo_run
    xgo_call leads_nodeParent code with q heap' up
    xgo_run 132
    refine ih (i := i + 1) (by omega) (by assumption) ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) ?_ ?_
    · go_state
    · xgo_midway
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
    (code : Linked G.p BtcdHeaderAMD64.image m)
    (types : BtcdTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 72) (3 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (chain : CtxAt G S (r 0) (r 3) (h :: l)) :
    Leads G.p G.lib ⟨btcdAMD64MedianTimeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MedianTimeBase, r, f, m, fs⟩ [(r 4 + 8#64, 16)] (3 * G.fee + 176)
        fun q _ =>
        q 0 = 0#64 ∧ q 3 = BitVec.ofNat 64 (medianTimePast (h :: l) + epoch) ∧
          q 1 = localZone) := by
  have own : Within S.I (0x9c8e40#64, 48) := types.int64.own
  have size : readLE S.start 0x9c8e40#64 8 = 8#64 := types.int64.read 0 8 8 (by decide)
  xgo_start 64
  xgo_run
  xgo_call rt.makeSlice _ _ _ _ _ 8 11 11 8 with q heap ⟨fresh, slice, zeros⟩
  xgo_run 132
  have some := fresh.ne_zero (by decide)
  refine leads_medianLoop (l := h :: l) (d := q 0) (i := 0) (k := 2 * G.fee)
    (c := 3 * G.fee + 176) (m := m) rfl (by assumption) tables ?_ ready slice ?_ ?_ ?_ ?_
    (Nat.zero_le _) (Nat.zero_le _) ?_ rfl ?_
  · go_state
  · xgo_midway
  · simp only [readMemory]
  · rfl
  · rfl
  · exact chain
  intro q' g' heap' mid code now start base index five times
  clear * - rt sort types tables globals ready spill slice some mid code now start base index five
    times
  have flag := rt.flag
  generalize q 0 = d at *
  generalize count : min 11 (h :: l).length = n at *
  have pos : 0 < n := by
    rw [List.length_cons] at count
    omega
  have few : n ≤ 11 := by omega
  xgo_resume 64
  xgo_run
  have number : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  xgo_call sort.convSlice _ _ _ _ _ with q heap ⟨fresh, header, ptr, len, cap⟩
  xgo_run
  replace times := (signedWords_same (m := heap') (m' := heap) (by omega) (by region)).trans times
  xgo_call sort.sortTimes _ _ _ _ _ d n with u done ⟨perm, order⟩
  · exact ⟨⟨slice.aligned, by have := slice.read.1; dsimp only at this ⊢; omega,
      fun j lt => slice.read.2 j (by dsimp only at lt; omega)⟩,
      by have := slice.write.1; dsimp only at this ⊢; omega,
      fun j lt => slice.write.2 j (by dsimp only at lt; omega)⟩
  xgo_run
  have half : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, number, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [half, number, ite_eq_right (by rw [BitVec.toNat_ofNat]; omega)]
  xgo_run 208
  have middle : readLE done (d + BitVec.ofNat 64 (8 * (n / 2))) 8 =
      BitVec.ofNat 64 (medianTimePast (h :: l)) := by
    have size : (((h :: l).take medianTimeSpan).map fun h => h.time.toNat).length = n := by
      rw [List.length_map, List.length_take, ← count]
      rfl
    have found := median_sorted (values := ((h :: l).take medianTimeSpan).map fun h => h.time.toNat)
      (sorted := signedWords done d n) (by simp [medianTimeSpan])
      (perm.trans (by
        rw [signedWords_same (m := heap) (by omega) (by region), times, List.map_map]
        rfl)) order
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
  xgo_run
  xgo_return
  exact ⟨trivial, (BitVec.add_comm _ _).trans (BitVec.ofNat_add _ _).symm, trivial⟩

end BtcLean.Impl.ISA.X86.Chain
