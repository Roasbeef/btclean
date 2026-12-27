import BtcLean.Impl.ISA.RV64.Chain.BtcdNodes
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.Model.Prepared
import BtcLean.Impl.ISA.RV64.Chain.Model.ReorgPage
import Mathlib.Data.List.GetD

/-!
  # btcd's getReorganizeNodes runs in the simple program

  Checked claims:
  * `runs_reorganizeNodes`: getReorganizeNodes returns for the two chains of
    `reorgBytes`, whatever their headers and the status of the new blocks are. So
    its theorem says something.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Go Wide

/-- The status bytes of the new chain, and the view of the old one. -/
def reorgSpots : List (Word × Nat) :=
  [(0x0f001270#64, 1), (0x0f001170#64, 1), (0x0f001070#64, 1), (0x0f0014f8#64, 24),
    (0x0f001510#64, 16)]

/-- getReorganizeNodes returns in this program. The block `z` is on another chain
than the tip `x`. The function returns the nodes of `x`, `y` and `z`, or it marks the
blocks above an invalid one. -/
theorem runs_reorganizeNodes (c : TwoChains) (small : c.sy < 256 ∧ c.sz < 256) :
    ∃ (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (m : Memory) (t d : Word)
      (ks hs : List (Word × Nat)),
      ChainAt G S (u 11) [c.z, c.y, c.g] ∧ ChainAt G S t [c.x, c.g] ∧
      readLE m (u 11 + 112#64) 1 = BitVec.ofNat 64 c.sz ∧
      readLE m (back S (u 11) 1 + 112#64) 1 = BitVec.ofNat 64 c.sy ∧
      Leads G.p G.lib ⟨btcdRV64BestNodesBase, u, m⟩ fun q =>
        (∀ j < 2, Clean m (back S (u 11) j)) ∧
            (∃ ds ls, NewLists G m q.mem (q.regs 10) (q.regs 11) ds ls [t]
              [back S (u 11) 1, u 11]) ∨
          ∃ j < 2, NodesMarked G S V (u 11) d ks hs ∅ m q.mem (q.regs 10) (q.regs 11) j := by
  obtain ⟨S, u, m, args, call⟩ := exists_call [] (by decide)
    (fun k => if k = 10 then 0x0f001400#64 else 0x0f001200#64)
    (spill := 16) (depth := 88 + 88) (calls := 6) (by decide) (by decide) (by decide)
  have u10 := args 10 (by decide) (by decide) (by decide)
  have u11 := args 11 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at u10 u11
  have ready := call.behind 1320 (by decide)
  rw [show BitVec.ofNat 64 (0x0f001000 + ([] : List (BitVec 8)).length) = 0x0f001000#64 from rfl]
    at ready
  obtain ⟨m', at_⟩ : ∃ m' : Memory, m' = fun x => if (x - 0x0f001000#64).toNat < 1320 then
    (reorgBytes c).getD (x - 0x0f001000#64).toNat 0 else m x := ⟨_, rfl⟩
  have writes : Changes [(u 2 + 8#64, 16), (0x0f001000#64, 1320)] m m' := fun x off => by
    rw [at_]
    exact ite_eq_right (outside_iff.mp off _ (.tail _ (.head _)))
  have page : Holds ⟨fun _ => True, m'⟩ 0x0f001000 (reorgBytes c) := by
    refine ⟨by rw [reorgBytes_length]; decide, fun j lt => ⟨trivial, ?_⟩⟩
    rw [reorgBytes_length] at lt
    have here : (BitVec.ofNat 64 (0x0f001000 + j) - 0x0f001000#64).toNat = j := by bv_omega
    rw [at_]
    dsimp only
    rw [here, ite_eq_left lt, List.getD_eq_getElem]
  obtain ⟨chain, chain', sy, sz, fields, lock, set, lock', view, nodes, none, up⟩ :=
    page.reorg (serve := fun pc => (table.lookup pc).getD id) S small
  have far : Away (u 2 + 8#64, 16) [(0x0f001000#64, 1320)] := ready.separate.1
  have low {x : Word} (hit : Hits (0x0f001000#64, 1320) x) : x.toNat < 0x20000000 := by
    have hit : (x - 0x0f001000#64).toNat < 1320 := hit
    bv_omega
  have off (s : Word × Nat) (sub : Covered [s] [(0x0f001000#64, 1320)]) : Off simple s :=
    fun x hit => .inl (by
      obtain ⟨q, mem, part⟩ := sub s (.head _)
      obtain rfl := List.mem_singleton.mp mem
      exact low (part x hit))
  have away : ∀ s ∈ [(u 2 + 8#64, 16), (0x0f0014c8#64, 24), (0x0f0014f0#64, 4)],
      Away s reorgInputs := by
    delta reorgInputs
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region, by region⟩
  obtain ⟨start, e⟩ := ready.prepared (K := reorgInputs)
    (l' := [(0x0f0014e8#64, 8)] ++ (reorgSpots ++ [(0x0f001520#64, 8)])) writes
    (by region) (by
      delta reorgSpots
      simp only [List.cons_append, List.nil_append]
      region)
    (by
      delta reorgSpots
      refine ⟨?_, ?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append]
      all_goals region)
    (by delta reorgInputs; region) (fun s mem => off s (by
      delta reorgInputs at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> region)) away
  have frozen (x : Word) (fixed : ¬simple.p.writable x) : m' x = m x :=
    writes x (outside_iff.mpr fun s mem hit => fixed (ready.able s mem x hit).1)
  have able (s : Word × Nat) (sub : Covered [s] [(0x0f001000#64, 1320)])
      (far : Away s reorgInputs) : Able simple (S.keep m' reorgInputs) s := by
    obtain ⟨q, mem, part⟩ := sub s (.head _)
    obtain rfl := List.mem_singleton.mp mem
    exact ((ready.able _ (.tail _ (.head _))).part part).keep far
  have place {k n : Nat} {al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 1320) :
      Owned simple.p.readable simple.p.writable al (BitVec.ofNat 64 (0x0f001000 + k), n) := by
    have at_ : (BitVec.ofNat 64 (0x0f001000 + k)).toNat = 0x0f001000 + k := by
      rw [BitVec.toNat_ofNat]
      omega
    have even : (0x0f001000 + k) % al = 0 := by
      have : al ∣ 0x0f001000 := (Nat.dvd_of_mod_eq_zero fit).trans (by decide)
      exact Nat.mod_eq_zero_of_dvd (this.add (Nat.dvd_of_mod_eq_zero step))
    refine ⟨⟨by dsimp only; rwa [at_], by dsimp only; omega, fun _ _ => trivial⟩, by
      dsimp only; omega, fun j lt => ?_⟩
    change 0x0f001000 ≤ (BitVec.ofNat 64 (0x0f001000 + k) + BitVec.ofNat 64 j).toNat
    dsimp only at lt
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  have back₁ : back (S.keep m' reorgInputs) 0x0f001200#64 1 = 0x0f001100#64 := up.1
  have back₂ : back (S.keep m' reorgInputs) 0x0f001200#64 2 = 0x0f001000#64 := by
    rw [← back_next, back₁]
    exact up.2.1
  have back₃ : back (S.keep m' reorgInputs) 0x0f001300#64 1 = 0x0f001000#64 := up.2.2
  have status : ∀ j < 3, (back (S.keep m' reorgInputs) (u 11) j + 112#64, 1) ∈ reorgSpots := by
    rw [u11]
    intro j lt
    interval_cases j
    · exact .head _
    · rw [back₁]
      exact .tail _ (.head _)
    · rw [back₂]
      exact .tail _ (.tail _ (.head _))
  have fork : ForkAt (S.keep m' reorgInputs) (u 11) [c.z, c.y, c.g] 0x0f001300#64 [c.x, c.g] 1 := by
    rw [u11]
    refine ⟨by simp, by simp, back₂.trans back₃.symm, fun d pos _ low => ?_⟩
    obtain rfl : d = 2 := by simp only [List.length_cons, List.length_nil] at low; omega
    exact fun same => absurd (back₁.symm.trans (same.trans
      (show _ = 0x0f001300#64 from rfl))) (by decide)
  have view' : ViewIn simple (S.keep m' reorgInputs) m' 0x0f0014f0#64 0x0f001510#64 0x0f001300#64 2
      [c.x, c.g] := by
    refine ⟨chain', view.1, view.2.1, view.2.2, le_rfl, fun k lt => ?_⟩
    have lt : k < 2 := lt
    interval_cases k
    · exact nodes.1.trans back₃.symm
    · exact nodes.2
  have result := leads_reorganizeNodes simple_runtime simple_indexLibrary (r := u)
    (i := 0x0f0014b0#64) (v := 0x0f0014f0#64) (d := 0x0f001520#64) (p := 0x0f001510#64) (cap := 2)
    (c := 1) (ks := reorgSpots) (hs := [(0x0f001520#64, 8)]) (K := ∅)
    (S := S.keep m' reorgInputs) (m := m') (a := [c.z, c.y, c.g]) (l := [c.x, c.g])
    (t := 0x0f001300#64) (e.constant call.list) (e.constant call.element)
    (call.best.frozen frozen) (call.jumps.frozen frozen) (call.lock.frozen frozen)
    (call.index.frozen frozen) (call.view.frozen frozen)
    (start.less (fun s mem => ⟨s, mem, .refl⟩)
      (fun s mem => ⟨s, List.mem_append_right _ mem, .refl⟩) start.separate le_rfl
      (show 3 * 48 + 1 * 0x10000 + 2 * 0x10000 + 2 * 0x10000 ≤ 6 * 0x10000 by decide))
    ?able ?away ?site call.spill lock lock' ?single ?bytes ?apart set ?marks ?spots
    (place (k := 1296) (n := 16) (by decide) (by decide) (by decide)) (u11 ▸ chain) view' fork
    (by decide) (by simp) status
  case able | away | single | bytes | apart =>
    delta reorgSpots
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals first
      | exact able _ (by region) (by delta reorgInputs; region)
      | region
      | exact fun ne => absurd rfl ne
      | exact fun _ => by region
      | exact place (k := 624) (by decide) (by decide) (by decide)
      | exact place (k := 368) (by decide) (by decide) (by decide)
      | exact place (k := 112) (by decide) (by decide) (by decide)
      | exact place (k := 1272) (by decide) (by decide) (by decide)
      | exact place (k := 1296) (by decide) (by decide) (by decide)
  case site =>
    rw [u10]
    exact ⟨(place (k := 1184) (n := 16) (by decide) (by decide) (by decide)).toShown,
      keep_within (by simp [reorgInputs]), fields.1, fields.2,
      place (k := 1200) (n := 64) (by decide) (by decide) (by decide),
      place (k := 1264) (n := 32) (by decide) (by decide) (by decide)⟩
  case marks =>
    exact ⟨by decide, (place (k := 1312) (n := 8) (by decide) (by decide) (by decide)).toShown,
      ⟨_, .head _, .refl⟩, [], none, rfl⟩
  case spots =>
    have here (s : Word × Nat) (mem : s ∈ reorgSpots) (sub : Covered [s] [(0x0f001000#64, 1320)]) :
        s ∈ reorgSpots ∧ Lasting simple m' s := ⟨mem, (off s sub).lasting
      (start.shown s (List.mem_append_right _ (List.mem_append_left _ mem)))⟩
    exact List.forall_mem_cons.mpr ⟨here (0x0f0014f8#64, 24) (by simp [reorgSpots]) (by region),
      List.forall_mem_singleton.mpr
        (here (0x0f001510#64, 16) (by simp [reorgSpots]) (by region))⟩
  refine ⟨simple, indexMaps, S.keep m' reorgInputs, u, m', 0x0f001300#64, 0x0f001520#64,
    reorgSpots, [(0x0f001520#64, 8)], u11 ▸ chain, chain', ?_, ?_, result.mono fun q back => ?_⟩
  · rw [u11]
    exact sz
  · rw [u11, back₁]
    exact sy
  · rcases back.out.2.2 with ⟨clean, -, ds, ls, lists⟩ | ⟨j, either, marked⟩
    · exact .inl ⟨fun j lt => clean j (.inr lt), ds, ls, lists⟩
    · exact .inr ⟨j, either.elim (fun one => one ▸ by decide) id, marked⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
