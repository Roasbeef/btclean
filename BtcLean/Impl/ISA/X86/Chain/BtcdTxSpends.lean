import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSpends
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The spent outputs in btcd's transaction check on x86-64

  CheckTransactionSanity puts the reference of each input into a Go map. It
  fails when the map already has the reference.

  Checked claims:
  * `leads_txSpends`: the loop leaves early exactly when two inputs spend the
    same output.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Pool Pointers InputAt count_le spendKey)
open BtcLean.Impl.ISA.RV64.Chain (mem_spendKeys spendKeys_concat)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags}
  {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs. The map has the keys of the inputs in `done`. The
rest of the function goes on at `0x7c1dfd` when two inputs spend the same output
and otherwise at `0x7c1e4b`. -/
theorem leads_txSpends {post : State → Prop} {tx d : Word} {e N cost : Nat}
    (sets : SetLibrary G V)
    (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    {n : Nat} (small : n < 2 ^ 63) (few : n ≤ N) (xs : List SegwitInput) (done : List OutPoint)
    {hs : List (Word × Nat)} {c : Nat}
    (st : TxState G S r₀ m₀ cost tx (e + (V.total N - c)) r m)
    (pool : Pool G.base S ⟨r₀ 4, [(r₀ 4 + 8#64, 8)], cost, m₀⟩ (r₀ 4 + 18446744073709551024#64)
      [(r₀ 4 + 18446744073709551024#64, 592), (r₀ 4 + 8#64, 8), (r₀ 4, 8)] hs m)
    (map : V.holds 0x9ffb60#64 m (r₀ 4 + 18446744073709551432#64)
      ([(r₀ 4 + 18446744073709551432#64, 48), (r₀ 4 + 18446744073709551072#64, 328)] ++ hs)
      (done.map spendKey).toFinset c)
    (count : done.length + xs.length = n)
    (at0 : r 0 = tx) (at1 : r 1 = d)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 3 = BitVec.ofNat 64 done.length)
    (rows : Pointers G.base S (InputAt G.base S) (d + BitVec.ofNat 64 done.length <<< 3) xs)
    (size : readLE m (r₀ 4 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n)
    (array : readLE m (r₀ 4 + 18446744073709551600#64) 8 = d)
    (unique : done.Nodup)
    (bad : ¬(done ++ xs.map fun s => s.input.prevout).Nodup → ∀ q g heap,
      TxState G S r₀ m₀ cost tx e q heap → Leads G.p G.lib ⟨0x7c1dfd#64, q, g, heap, fs⟩ post)
    (good : (done ++ xs.map fun s => s.input.prevout).Nodup → ∀ q g heap, q 0 = tx →
      TxState G S r₀ m₀ cost tx e q heap → Leads G.p G.lib ⟨0x7c1e4b#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c1dca#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m done hs c with
  | nil =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    xgo_resume 584
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simpa using unique) r _ m at0
      ⟨now.less (fun _ h => ⟨_, h, .refl⟩) (fun _ h => ⟨_, h, .refl⟩) (fun _ h => nomatch h) le_rfl
        (by omega), code, mid, own, arg⟩
  | cons x xs ih =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    obtain ⟨shown, inside, one, rest⟩ := rows_cons rows
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    have hash : Shown (reads G.p) 1 _ := one.hash.shown
    rw [List.length_cons] at count
    xgo_resume 584
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    refine leads_find sets now pool (n := 36) (g := 328)
      (ps := [(r₀ 4 + 18446744073709551432#64, 48), (r₀ 4 + 18446744073709551072#64, 328)])
      (K := (done.map spendKey).toFinset) (c := c) (b := spendKey x.input.prevout)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_2 =>
      refine pool_map pool sets map (l₂ := [(r₀ 4 + 18446744073709551400#64, 8),
        (r₀ 4 + 18446744073709551424#64, 8), (r₀ 4 + 18446744073709551024#64, 8)])
        (by region) (by region) ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨by region, by region, by region⟩
    case refine_16 =>
      simp only [↓readPut]
      exact now.held_input (own'.part (by region))
    case refine_17 =>
      simp only [↓readPut]
      exact one.key (now.stores (by region)).world.still
    case refine_20 =>
      xgo_next q heap ⟨pool, map, found⟩
      by_cases dup : x.input.prevout ∈ done
      · rw [ite_eq_left (mem_spendKeys.mpr dup)] at found
        xgo_run
        rw [ite_eq_right (by rw [found]; decide)]
        refine bad (fun all => ?_) _ _ _ ⟨?_, code, ?_, ?_, ?_⟩
        · exact (List.nodup_append.mp all).2.2 _ dup _ List.mem_cons_self rfl
        · go_state
        · xgo_midway
        all_goals xtx_fact
      rw [ite_eq_right (mem_spendKeys.not.mpr dup)] at found
      xgo_run
      rw [ite_eq_left found]
      xgo_run
      refine leads_insert sets now pool (n := 36) (g := 328)
        (ps := [(r₀ 4 + 18446744073709551432#64, 48), (r₀ 4 + 18446744073709551072#64, 328)])
        (K := (done.map spendKey).toFinset) (c := c) (b := spendKey x.input.prevout)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_2 =>
        refine pool_map pool sets map (l₂ := [(r₀ 4 + 18446744073709551024#64, 8)])
          (by region) (by region) ?_
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        region
      case refine_3 =>
        refine (List.toFinset_card_le (done.map spendKey)).trans_lt ?_
        rw [List.length_map]
        omega
      case refine_16 =>
        simp only [↓readPut]
        exact now.held_input (own'.part (by region))
      case refine_17 =>
        simp only [↓readPut]
        exact one.key (now.stores (by region)).world.still
      case refine_21 =>
        simp only [↓readPut]
        exact pool.away_input (own'.part (by region))
      case refine_22 =>
        clear found
        intro hs c
        xgo_next q heap ⟨pool, map, elem⟩
        xgo_run 1354
        have rest := rows_next rest
        refine ih (done ++ [x.input.prevout]) (c := c) ⟨now, code, by xgo_midway, by xtx_fact,
          by xtx_fact⟩ pool (by rw [spendKeys_concat]; exact map)
          (by simp only [List.length_append, List.length_singleton]; omega) (by xtx_fact)
          (by xtx_fact) (by xtx_fact) ?_ ?_ (by xtx_fact) (by xtx_fact)
          (List.nodup_append.mpr ⟨unique, List.nodup_singleton _, ?_⟩)
          (fun h => bad ?_) (fun h => good ?_)
        · simp only [↓readPut, List.length_append, List.length_singleton, BitVec.ofNat_add]
        · rwa [List.length_append, List.length_singleton]
        · rintro a one b two rfl
          exact dup (List.mem_singleton.mp two ▸ one)
        · simpa [List.append_assoc] using h
        · simpa [List.append_assoc] using h
      all_goals xgo_side
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
