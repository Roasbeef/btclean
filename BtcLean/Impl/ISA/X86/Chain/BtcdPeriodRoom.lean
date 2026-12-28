import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.PeriodScratch
import BtcLean.Impl.ISA.X86.Chain.PeriodStates

/-!
  # Room for one more node in btcd's loop over the periods on x86-64

  The function appends the last block of a period to a slice. The first four nodes go to an
  array on the stack. If there is no more room, then the runtime moves the slice.

  Checked claims:
  * `leads_periodRoom`: the slice has room for one more node, and it still has the others.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Able Given IndexView StateView Slots back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite free_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e v u fs : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory} {g : Flags}

set_option maxRecDepth 65536 in
/-- The runtime moves the slice to a new array. -/
private theorem leads_periodGrow (libs : PeriodLibs G S V W t o j')
    (facts : PeriodFacts G S V J r m)
    (run : PeriodRun G S W J e cap j ms c r q m heap (k + (G.fee + 4 * (8 * (j + 1)))))
    (lt : j + 1 < 2 ^ 24) (node : readLE heap (r 4 + 18446744073709551528#64) 8 = v)
    (place : readLE heap (r 4 + 18446744073709551536#64) 8 = e)
    (mark : readLE heap (r 4 + 18446744073709551491#64) 1 = 1#64) (full : cap = j)
    (at1 : q 1 = BitVec.ofNat 64 cap) (at2 : q 2 = BitVec.ofNat 64 (j + 1)) :
    Leads G.p G.lib ⟨0x7bff67#64, q, g, heap, fs⟩ (PeriodRoom G S W J v j ms c r m fs k) := by
  subst full
  xperiod_open facts libs run
  have type : Within S.I (0xa7f520#64, 48) := libs.pointer.own
  have width : readLE S.start 0xa7f520#64 8 = 8#64 := libs.pointer.read 0 8 8 (by decide)
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool libs.msg.growSlice _ _ _ _ _ 8 cap 1 cap 8 with q₁ heap
    ⟨cap', more, few, len', size', new, mine, copy⟩
  replace picks := (picks.same (heap := Btcd.RiscV.storeLE 8 _
    (r 4 + 18446744073709551416#64) 8126341#64) (by region)).copy copy
  replace pool := pool.cons_stores was
    (w := [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
      (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap)])
    able (by region) new
  replace map := libs.states.same map bytes
  clear copy was
  xgo_run 464
  refine .done ⟨rfl, rfl, q₁ 0, cap',
    ⟨now.less (by region) (by region) (by region) le_rfl (by omega),
    pool.less (by region),
    fun s mem => (fresh s mem).last (pool.held s mem), ⟨jumps, header, index, work, time⟩,
    by dsimp only; xgo_midway, ?_, ?_, ?_, ?_, ask.same (by dsimp only; region),
    free_same free (by dsimp only; region), mine, by region, ⟨by omega, by omega⟩, picks, map,
    valid, voted⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals try xperiod_side

set_option maxRecDepth 65536 in
/-- The function makes room for one more node. -/
theorem leads_periodRoom (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (run : PeriodRun G S W J e cap j ms c r q m heap (k + (G.fee + 4 * (8 * (j + 1)))))
    (lt : j + 1 < 2 ^ 24) (node : readLE heap (r 4 + 18446744073709551528#64) 8 = v)
    (len : readLE heap (r 4 + 18446744073709551496#64) 8 = BitVec.ofNat 64 j)
    (size : readLE heap (r 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 cap)
    (place : readLE heap (r 4 + 18446744073709551536#64) 8 = e)
    (mark : readLE heap (r 4 + 18446744073709551491#64) 1 = u)
    (used : u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64) :
    Leads G.p G.lib ⟨0x7bff15#64, q, g, heap, fs⟩ (PeriodRoom G S W J v j ms c r m fs k) := by
  have run' := run
  xperiod_open facts libs run
  have fits : (BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 j + 1#64).toNat ↔ cap ≤ j := by
    bv_omega
  have grow : ∀ (u : Nat → Word) g, (∀ i ∈ [4, 5, 14, 46, 47, 48], u i = q i) →
      u 1 = BitVec.ofNat 64 cap → u 2 = BitVec.ofNat 64 (j + 1) → cap = j →
      (readLE heap (r 4 + 18446744073709551491#64) 1 = 1#64) →
      Leads G.p G.lib ⟨0x7bff67#64, u, g, heap, fs⟩ (PeriodRoom G S W J v j ms c r m fs k) := by
    intro u g' same at1 at2 full one
    refine leads_periodGrow libs facts
      { run' with mid := { run'.mid with
          top := by rw [same 4 (by decide)]; exact run'.mid.top
          base := by rw [same 5 (by decide)]; exact run'.mid.base
          thread := by rw [same 14 (by decide)]; exact run'.mid.thread
          forward := by
            have old := run'.mid.forward
            unfold Forward at old ⊢
            rw [same 48 (by decide)]
            exact old
          low := by rw [same 46 (by decide)]; exact run'.mid.low
          high := by rw [same 47 (by decide)]; exact run'.mid.high } }
      lt node place one full at1 at2
  xgo_run
  by_cases more : j < cap
  · rw [ite_eq_right (fits.not.mpr (by omega))]
    obtain rfl : u = 1#64 := used.resolve_left fun no => by omega
    xgo_run 464
    refine .done ⟨rfl, rfl, e, cap,
      ⟨now.less (by region) (by region) (by region) le_rfl (by omega), pool, fresh,
      ⟨jumps, header, index, work, time⟩, by dsimp only; xgo_midway, ?_, ?_, ?_, ?_, ask,
      free, list, far, room, picks, map, valid, voted⟩, more, ?_, ?_, ?_, ?_, node⟩
    all_goals dsimp only
    all_goals try xperiod_side
  · rw [ite_eq_left (fits.mpr (by omega))]
    by_cases small : u = 0#64
    · obtain ⟨rfl, rfl, rfl⟩ := used.resolve_right fun one => by rw [one] at small; cases small
      have buffer : Owned (reads G.p) (writes G.p) 8 (r 4 + 18446744073709551560#64, 8 * 4) := by
        simp only [Nat.reduceMul]
        region
      have able : ∀ s ∈ [(r 4 + 18446744073709551560#64, 32)], Able G.base S s := fun s one =>
        now.able s (by rw [List.mem_singleton.mp one]; exact .tail _ (.head _))
      xgo_run 464
      refine .done ⟨rfl, rfl, r 4 + 18446744073709551560#64, 4,
        ⟨?_, ?_, ?_, ⟨jumps, header, index, work, time⟩, by dsimp only; xgo_midway, ?_, ?_, ?_,
          ?_, ask.same (by dsimp only; region), free_same free (by dsimp only; region), buffer,
          by region, ⟨by omega, by omega⟩, fun _ lt => by omega, ?_, valid, voted⟩,
        by omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only
      case refine_1 => go_state
      case refine_2 =>
        refine (pool.stores (w := [(r 4 + 18446744073709551560#64, 32)]) able (by region)).less ?_
        region
      case refine_3 =>
        exact fun s mem => (fresh s mem).last ((pool.stores
          (w := [(r 4 + 18446744073709551560#64, 32)]) able (by region)).held s mem)
      case refine_8 =>
        refine libs.states.same map
          (pool.same (w := [(r 4 + 18446744073709551560#64, 32)]) ?_ ?_) <;> region
      all_goals try xperiod_side
      all_goals try rfl
    · obtain rfl : u = 1#64 := used.resolve_left fun no => small no.1
      have signed : (BitVec.ofNat 64 j + 1#64).toInt = j + 1 := by
        rw [← BitVec.ofNat_add, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_ofNat]
        omega
      have full : cap = j := by omega
      xgo_run 423
      rw [signed]
      refine leads_branch (fun many => ?_) fun few => ?_
      · refine grow _ _ (fun i mem => ?_) rfl ?_ full mark
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact (BitVec.ofNat_add ..).symm
      · xgo_run 423
        refine grow _ _ (fun i mem => ?_) rfl ?_ full mark
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact (BitVec.ofNat_add ..).symm

end BtcLean.Impl.ISA.X86.Chain
