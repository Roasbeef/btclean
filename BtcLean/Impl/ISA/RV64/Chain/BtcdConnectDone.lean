import BtcLean.Impl.ISA.RV64.Chain.BestAfter
import BtcLean.Impl.ISA.RV64.Chain.BestTactic

/-!
  # The end of btcd's connectBestChain for a connected block

  Checked claims:
  * `leads_bestDone`: the function marks the block as valid and saves the index, if this
    has not happened yet. Then it returns true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g f : Word} {s : BestStore} {l a : List BlockHeader}
  {W : Word → Word} {c : CoinState} {h : BlockHeader} {rs old : List (Word × Nat)}
  {cost e depth : Nat}

/-- A status is a byte. -/
private theorem byte_known {b : BitVec 8} : b.zeroExtend 64 &&& 0xff#64 = b.zeroExtend 64 := by
  bv_decide

/-- A bit that is set already changes nothing. -/
private theorem withFlag_known {x : Word} (byte : W x &&& 0xff#64 = W x)
    (set : W x &&& 2#64 ≠ 0#64) : withFlag W x 2#64 = W := by
  have same : (W x ||| 2#64) &&& 0xff#64 = W x := by
    generalize W x = w at *
    bv_decide
  rw [withFlag, same, Function.update_eq_self]

/-- The return for a connected block. -/
abbrev BestDone (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (q : Nat → Word) (heap : Memory) :
    Prop :=
  q 10 = 1#64 ∧ q 11 = 0#64 ∧ ∃ hs, BestAfter G V C S m heap old (u 10) i v
    { s with marks := hs, dirty := ∅ } t l (withFlag W (u 11) 2#64) c

set_option maxRecDepth 65536 in
/-- The function returns true. -/
private theorem leads_bestTrue (parts : Linked G.p ConnectPart.image m)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m) :
    Leads G.p G.lib ⟨0x2e1306#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      fun q heap => q 10 = 1#64 ∧ q 11 = 0#64 ∧
        BestAfter G V C S m₀ heap old (u 10) i v s t l W c) := by
  obtain ⟨⟨now, pool, fresh, rest, top, thread, ⟨back, chain, node, block, previous, slow⟩,
    index⟩, coins⟩ := run
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := rest
  delta bestRanges at now pool away
  go_run
  go_return
  exact ⟨trivial, trivial, fresh, index, coins⟩

set_option maxRecDepth 65536 in
/-- The function marks the block as valid if this has not happened yet. -/
theorem leads_bestDone (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (db : Database G V S i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (deep : G.deep + 512 ≤ depth) (mem : (u 11 + 112#64, 1) ∈ s.status) (clean : s.dirty = ∅)
    (chain : ChainAt G S (u 11) (h :: a)) (known : readLE m (bestFlag u) 8 = f)
    (valid : f = 0#64 ∧ W (u 11) &&& 2#64 ≠ 0#64 ∨ f = 1#64)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : V.total 0 + 3 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2e1256#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      (BestDone G V C S m₀ old u i v s t l W c)) := by
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  delta bestRanges at away
  delta bestFlag at known
  have cheap : V.total s.dirty.card + 3 * G.fee ≤ e := by rwa [clean, Finset.card_empty]
  best_facts
  rcases valid with ⟨rfl, set⟩ | rfl
  · go_run
    best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).status lib coins code deep ?_ ?_ ?_
      with q₁ heap value
    go_run
    have some : ¬(W (u 11) &&& 2#64).toNat < 1 := fun lt =>
      set (BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp lt))
    simp only [ite_eq_right some, show (0#64 &&& 255#64 : Word) = 0#64 from rfl, reduceIte]
    have byte : W (u 11) &&& 0xff#64 = W (u 11) := by
      rw [← run.index.status _ mem, readByte]
      exact byte_known
    have same := withFlag_known byte set
    refine (leads_bestTrue parts (run.scratch lib coins (fun _ _ => rfl) ?_ ?_)).mono fun x back =>
      back.imp fun q heap ⟨one, nil, after⟩ => ⟨one, nil, s.marks, ?_⟩
    · rfl
    · rfl
    · rw [same, ← clean]
      exact after
  · go_run
    best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).mark lib coins locks code deep ?_ ?_
      (b := 2#64) ?_ mem chain ?_ ?_ with s₁ c₁ q₁ heap ⟨rfl, hs, rfl⟩
    go_run
    best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).flush rt lib coins db works type jumps
      locks code deep ?_ ?_ ?_ with s₂ c₂ q₂ heap ⟨zero, rfl, hs, rfl⟩
    go_run
    refine (leads_bestTrue parts (run.scratch lib coins (fun _ _ => rfl) ?_ ?_)).mono fun x back =>
      back.imp fun q heap ⟨one, nil, after⟩ => ⟨one, nil, hs, after⟩ <;> rfl

end BtcLean.Impl.ISA.RV64.Chain
