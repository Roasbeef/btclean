import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The spent outputs in btcd's transaction check on RV64

  CheckTransactionSanity puts the reference of each input into a Go map. It
  fails when the map already has the reference.

  Checked claims:
  * `mem_spendKeys`, `spendKeys_concat`: the keys of the map stand for the
    references.
  * `leads_txSpends`: the loop leaves early exactly when two inputs spend the
    same output.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory}

/-- The set has the key of an output only if the list has the output. -/
theorem mem_spendKeys {o : OutPoint} {l : List OutPoint} :
    spendKey o ∈ (l.map spendKey).toFinset ↔ o ∈ l := by
  rw [List.mem_toFinset, List.mem_map_of_injective spendKey_injective]

/-- One more output is one more key. -/
theorem spendKeys_concat {o : OutPoint} {l : List OutPoint} :
    ((l ++ [o]).map spendKey).toFinset = insert (spendKey o) (l.map spendKey).toFinset := by
  rw [List.map_append, List.toFinset_append, Finset.union_comm]
  rfl

set_option maxRecDepth 65536 in
/-- The loop over the inputs. The map has the keys of the inputs in `done`. The
rest of the function goes on at `0x2f99cc` when two inputs spend the same output
and otherwise at `0x2f9a08`. -/
theorem leads_txSpends {post : Btcd.RiscV.State → Prop} {A : Activation} {sp tx self back : Word}
    {e N : Nat} (sets : SetLibrary G V)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 584))
    {n : Nat} (small : n < 2 ^ 63) (few : n ≤ N) (xs : List SegwitInput) (done : List OutPoint)
    {hs : List (Word × Nat)} {c : Nat}
    (st : TxState G S A sp tx self back (e + (V.total N - c)) r m)
    (pool : Pool G S A sp [(sp, 584), (sp + 592#64, 8)] hs m)
    (map : V.holds 0x4e91c0#64 m (sp + 408#64) ([(sp + 408#64, 48), (sp + 64#64, 328)] ++ hs)
      (done.map spendKey).toFinset c)
    (count : done.length + xs.length = n)
    (at5 : r 5 = tx)
    (len : r 7 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 done.length)
    (rows : Pointers G S (InputAt G S) (r 6) xs)
    (size : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 n)
    (unique : done.Nodup)
    (bad : ¬(done ++ xs.map fun s => s.input.prevout).Nodup → ∀ q heap,
      TxState G S A sp tx self back e q heap → Leads G.p G.lib ⟨0x2f99cc#64, q, heap⟩ post)
    (good : (done ++ xs.map fun s => s.input.prevout).Nodup → ∀ q heap, q 5 = tx →
      TxState G S A sp tx self back e q heap → Leads G.p G.lib ⟨0x2f9a08#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f99a2#64, r, m⟩ post := by
  induction xs generalizing r m done hs c with
  | nil =>
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simpa using unique) r m at5
      ⟨now.less (fun _ h => ⟨_, h, .refl⟩) (fun _ h => ⟨_, h, .refl⟩) (fun _ h => nomatch h) le_rfl
        (by omega), jumps, code, top, thread, link, own, arg⟩
  | cons x xs ih =>
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    obtain ⟨shown, inside, one, rest⟩ := rows
    have shown' := one.shown
    have own' := one.own
    have still := now.world.still
    have skirts := now.skirts
    have hash := one.hash.shown
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    refine leads_find sets now pool (n := 36) (g := 328)
      (ps := [(sp + 408#64, 48), (sp + 64#64, 328)]) (K := (done.map spendKey).toFinset) (c := c)
      (b := spendKey x.input.prevout)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_2 =>
      refine pool.map sets map (w := [(sp + 48#64, 8), (sp + 576#64, 8), (sp + 400#64, 8)])
        (by region) (by region) ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨by region, by region, by region⟩
    case refine_11 =>
      simp only [↓readPut]
      exact now.held_input (own'.part (by region))
    case refine_12 =>
      simp only [↓readPut]
      exact one.key (now.stores (by region)).world.still
    case refine_15 =>
      go_next q heap ⟨pool, map, found⟩
      by_cases dup : x.input.prevout ∈ done
      · rw [ite_eq_left (mem_spendKeys.mpr dup)] at found
        go_run 1044
        refine bad (fun all => ?_) _ _ ⟨?_, jumps, code, ?_, ?_, ?_, ?_, ?_⟩
        · exact (List.nodup_append.mp all).2.2 _ dup _ List.mem_cons_self rfl
        · go_state
        all_goals go_side
        all_goals simp only [readMemory]
      rw [ite_eq_right (mem_spendKeys.not.mpr dup)] at found
      go_run
      refine leads_insert sets now pool (n := 36) (g := 328)
        (ps := [(sp + 408#64, 48), (sp + 64#64, 328)]) (K := (done.map spendKey).toFinset) (c := c)
        (b := spendKey x.input.prevout)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_3 =>
        refine (List.toFinset_card_le (done.map spendKey)).trans_lt ?_
        rw [List.length_map]
        omega
      case refine_11 =>
        simp only [↓readPut]
        exact now.held_input (own'.part (by region))
      case refine_12 =>
        simp only [↓readPut]
        exact one.key still
      case refine_16 =>
        simp only [↓readPut]
        exact pool.away_input (own'.part (by region))
      case refine_17 =>
        clear found
        intro hs c
        go_next q heap ⟨pool, map, elem⟩
        go_run 1002
        refine ih (done ++ [x.input.prevout]) (c := c) ⟨now, jumps, code, ?_, ?_, ?_, ?_, ?_⟩ pool
          (by rw [spendKeys_concat]; exact map)
          (by simp only [List.length_append, List.length_singleton]; omega) ?_ ?_ ?_ ?_ ?_
          (List.nodup_append.mpr ⟨unique, List.nodup_singleton _, ?_⟩)
          (fun h => bad ?_) (fun h => good ?_)
        case refine_9 => simpa only [↓readPut] using rest
        case refine_11 =>
          rintro a one b two rfl
          exact dup (List.mem_singleton.mp two ▸ one)
        case refine_12 => simpa [List.append_assoc] using h
        case refine_13 => simpa [List.append_assoc] using h
        all_goals first
          | simp only [readMemory]
          | simp only [↓readPut, List.length_append, List.length_singleton, BitVec.ofNat_add]
      all_goals go_side
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
