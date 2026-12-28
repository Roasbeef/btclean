import BtcLean.Impl.ISA.RV64.Chain.PeriodTactic

/-!
  # Room for one more node in btcd's loop over the periods on RV64

  The function appends the last block of a period to a slice. The first four nodes go to an
  array on the stack. If there is no more room, then the runtime moves the slice.

  Checked claims:
  * `leads_periodRoom`: the slice has room for one more node, and it still has the others.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

/-- The slice has room for the node `v`. The function goes on to store it. -/
def PeriodRoom (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (v : Word) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2f1bca#64 ∧ ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧ j < cap ∧
    s.regs 5 = 1#64 ∧ s.regs 6 = BitVec.ofNat 64 cap ∧ s.regs 9 = e ∧
    s.regs 11 = BitVec.ofNat 64 (j + 1) ∧
    readLE s.mem (r 2 + 18446744073709551536#64) 8 = v

set_option maxRecDepth 65536 in
/-- The runtime moves the slice to a new array. -/
private theorem leads_periodGrow (libs : PeriodLibs G S V W t o g g')
    (facts : PeriodFacts G S V J r)
    (run : PeriodRun G S W J e cap j ms c r q m heap (k + (G.fee + 4 * (8 * (j + 1)))))
    (lt : j + 1 < 2 ^ 24) (node : readLE heap (r 2 + 18446744073709551536#64) 8 = v)
    (place : readLE heap (r 2 + 18446744073709551544#64) 8 = e)
    (mark : readLE heap (r 2 + 18446744073709551499#64) 1 = 1#64) (full : cap = j)
    (at6 : q 6 = BitVec.ofNat 64 cap) (at11 : q 11 = BitVec.ofNat 64 (j + 1)) :
    Leads G.p G.lib ⟨0x2f1bb0#64, q, heap⟩ (PeriodRoom G S W J v j ms c r m k) := by
  subst full
  period_open facts libs run
  have type : Within S.I (0x55bd20#64, 48) := libs.pointer.own
  have width : readLE S.start 0x55bd20#64 8 = 8#64 := libs.pointer.read 0 8 8 (by decide)
  have was := pool
  go_run
  go_keep pool libs.msg.growSlice _ _ _ 8 cap 1 cap 8 with q₁ heap
    ⟨cap', more, few, len', size', new, mine, copy⟩
  replace picks := picks.copy copy
  replace pool := pool.cons new was.live
  replace map := libs.states.same map bytes
  clear copy was
  go_run 362
  refine .done ⟨rfl, q₁ 10, cap', ?_, more, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · refine ⟨by go_state, pool.less (by region), fun s mem => (fresh s mem).last (pool.held s mem),
      ⟨jumps, votes, header, index, work, time⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ask.same (by region), free_same free (by region), mine, by region, ⟨by omega, by omega⟩,
      picks, map, valid, voted⟩
    all_goals period_side
  all_goals period_side

set_option maxRecDepth 65536 in
/-- The function makes room for one more node. -/
theorem leads_periodRoom (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (run : PeriodRun G S W J e cap j ms c r q m heap (k + (G.fee + 4 * (8 * (j + 1)))))
    (lt : j + 1 < 2 ^ 24) (node : readLE heap (r 2 + 18446744073709551536#64) 8 = v)
    (len : readLE heap (r 2 + 18446744073709551504#64) 8 = BitVec.ofNat 64 j)
    (size : readLE heap (r 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 cap)
    (place : readLE heap (r 2 + 18446744073709551544#64) 8 = e)
    (mark : readLE heap (r 2 + 18446744073709551499#64) 1 = u)
    (used : u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64) :
    Leads G.p G.lib ⟨0x2f1b6c#64, q, heap⟩ (PeriodRoom G S W J v j ms c r m k) := by
  have run' := run
  period_open facts libs run
  have fits : (BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 j + 1#64).toNat ↔ cap ≤ j := by
    bv_omega
  go_run
  by_cases more : j < cap
  · rw [ite_eq_right (fits.not.mpr (by omega))]
    obtain rfl : u = 1#64 := used.resolve_left fun no => by omega
    go_run 362
    refine .done ⟨rfl, e, cap, ⟨now.cheaper (by omega), pool, fresh,
      ⟨jumps, votes, header, index, work, time⟩, ?_, ?_, home, methods', object, cell, wide, ask,
      free, list, far, room, picks, map, valid, voted⟩, more, ?_, ?_, ?_, ?_, node⟩
    all_goals dsimp only
    all_goals period_side
  · rw [ite_eq_left (fits.mpr (by omega))]
    by_cases small : u = 0#64
    · obtain ⟨rfl, rfl, rfl⟩ := used.resolve_right fun one => by rw [one] at small; cases small
      have buffer : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551568#64, 8 * 4) := by
        simp only [Nat.reduceMul]
        region
      go_run 362
      refine .done ⟨rfl, r 2 + 18446744073709551568#64, 4, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only
      · have able : ∀ s ∈ [(r 2 + 18446744073709551568#64, 32)], Able G S s := fun s one =>
          now.able s (by rw [List.mem_singleton.mp one]; exact .tail _ (.head _))
        refine ⟨by go_state, ?_, ?_,
          ⟨jumps, votes, header, index, work, time⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ask.same (by region), free_same free (by region), buffer, by region,
          ⟨by omega, by omega⟩, fun _ lt => by omega, ?_, valid, voted⟩
        case refine_1 =>
          refine (pool.stores (w := [(r 2 + 18446744073709551568#64, 32)]) able (by region)).less ?_
          region
        case refine_2 =>
          refine fun s mem => (fresh s mem).last ((pool.stores
            (w := [(r 2 + 18446744073709551568#64, 32)]) able (by region)).held s mem)
        case refine_10 =>
          refine libs.states.same map
            (pool.same (w := [(r 2 + 18446744073709551568#64, 32)]) ?_ ?_) <;> region
        all_goals period_side
      all_goals period_side
    · obtain rfl : u = 1#64 := used.resolve_left fun no => small no.1
      have signed : (BitVec.ofNat 64 j + 1#64).toInt = j + 1 := by
        rw [← BitVec.ofNat_add, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_ofNat]
        omega
      have grow : ∀ u : Nat → Word, u 2 = r 2 + 18446744073709551416#64 → u 27 = G.thread →
          u 6 = BitVec.ofNat 64 cap → u 11 = BitVec.ofNat 64 (j + 1) →
          Leads G.p G.lib ⟨0x2f1bb0#64, u, heap⟩ (PeriodRoom G S W J v j ms c r m k) :=
        fun u at2 at27 at6 at11 => leads_periodGrow libs facts
          { run' with top := at2, thread := at27 } lt node place mark
          (by have := room.1; omega) at6 at11
      go_run
      rw [signed]
      refine leads_branch (fun many => ?_) fun few => ?_
      · refine grow _ ?_ ?_ ?_ ?_ <;> period_side
      · go_run 336
        refine grow _ ?_ ?_ ?_ ?_ <;> period_side

end BtcLean.Impl.ISA.RV64.Chain
