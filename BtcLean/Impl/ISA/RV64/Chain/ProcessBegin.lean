import BtcLean.Impl.ISA.RV64.Chain.BlockStore
import BtcLean.Impl.ISA.RV64.Chain.ProcessState

/-!
  # The state behind the start of btcd's ProcessBlock

  Checked claims:
  * `ProcessState.begin`: the state behind the lock and the hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word} {c : CoinState}
  {depth e k : Nat} {back x fl : Word} {B : BtcLean.Block} {j : Nat} {bxs : List Word}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans} {q : Nat → Word}
  {m m₀ : Memory}

/-- The function has the lock and the hash. The memory `m₀` of the entry has the blocks, the
orphans and the caches. The function has not changed them. -/
theorem ProcessState.begin
    (run : HoldRun G V C S H ((x + 8#64, 64) :: processFrame H) [] s t (C.after c.chain).headers
      W c depth e q m) (base : H.base = m) (lib : IndexLibrary G V)
    (orphans : OrphanLibrary G O H.b) (slots : ProcessSlots H.sp back H.b x fl m)
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64)
    (cells : BlockCells G S m [] x B j)
    (state : BlocksAt G V C S m₀ H.b H.i H.v s t c W f T ms k)
    (grants : Grants G S H (boxCells bxs ++ (hs ++ (ms ++ os))))
    (old : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), r ∈ H.old) (held : (x + 8#64, 64) ∈ H.old)
    (same : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Same r m₀ m) (off : Off G (x + 8#64, 64))
    (pairs : (boxCells bxs).Pairwise Apart)
    (away : ∀ r ∈ boxCells bxs, Away r (hs ++ (ms ++ os)))
    (far : ∀ r ∈ hs, Away r (ms ++ os)) (apart : ∀ r ∈ ms, Away r os)
    (caches : List.Forall₂ (Caches G m₀ hs) bxs B.txs.val) (pool : O.holds S m₀ H.b os P)
    (code : ProcessCode G C O m) :
    ProcessState G V C O S H s t W c depth e back x fl (readLE m (H.sp + 136#64) 8) B j bxs hs ms
      os f T k P q m := by
  have mine {r : Word × Nat} (mem : r ∈ ms ++ os) : r ∈ boxCells bxs ++ (hs ++ (ms ++ os)) :=
    List.mem_append_right _ (List.mem_append_right _ mem)
  have store : ProcessStore G S H x bxs hs ms os := by
    refine ⟨grants, fun r mem y hit => ?_, off, held, pairs, away, far, apart⟩
    rw [base]
    exact ⟨((grants r mem).2.1 y hit).1, ((grants r mem).2.1 y hit).2.1,
      (run.now.held r (List.mem_append_right _ (grants r mem).1) y hit).live,
      fun _ => ⟨r, old r mem, hit⟩⟩
  refine ⟨⟨run, slots, rfl, taken, cells⟩, base,
    { state with
      index := run.index
      coins := run.coins
      nodes := lib.nodes_same state.nodes fun r mem => same r (mine (List.mem_append_left _ mem)) },
    store, caches_same caches (fun r mem => same r (List.mem_append_left _ mem))
      (List.Subset.refl _) fun r mem => same r (List.mem_append_right _ (List.mem_append_left _
        mem)), orphans.same pool fun r mem => same r (mine (List.mem_append_right _ mem)), code⟩

end BtcLean.Impl.ISA.RV64.Chain
