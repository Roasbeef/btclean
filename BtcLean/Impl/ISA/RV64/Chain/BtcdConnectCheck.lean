import BtcLean.Impl.ISA.RV64.Chain.BestAfter
import BtcLean.Impl.ISA.RV64.Chain.BestTactic

/-!
  # The check of a new block in btcd's connectBestChain

  Checked claims:
  * `leads_bestCheck`: if checkConnectBlock accepts the block, then the function marks it as
    valid and saves the index. Otherwise it marks the block as invalid, saves the index
    and returns the error.

  Unfinished: when `checkConnectBlock` refuses a block, the function now calls
  `resetBestHeaderIfInvalid`, and the proof does not follow this call yet.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g f p : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B : BtcLean.Block} {rs old : List (Word × Nat)}
  {cost e depth : Nat}

set_option maxRecDepth 65536 in
/-- The function calls checkConnectBlock and stores the result. -/
theorem leads_bestCheck (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (db : Database G V S i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (coinCode : Linked G.p C.code m)
    (parts : Linked G.p ConnectPart.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (mem : (u 11 + 112#64, 1) ∈ s.status)
    (chain : ChainAt G S (u 11) (B.header :: (C.after c.chain).headers)) (settled : c.ahead = none)
    (block : c.blocks (u 12) B (c.chain.length + 1)) (view : c.view = some (p, c.chain))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (genesis : B.header.hash ≠ C.params.genesis.header.hash)
    (a₀ : q 10 = u 10) (a₁ : q 11 = u 11) (a₂ : q 12 = u 12) (a₃ : q 13 = p) (a₄ : q 14 = 0#64)
    (link : q 1 = 0x2e10aa#64) (known : readLE m (bestFlag u) 8 = f)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : C.cost (c.count + B.size) + V.total s.dirty.card + 3 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2fc0d0#64, q, m⟩ fun x => ∃ hs cs k, k ≤ c.count + B.size ∧
      (C.accepts (C.after c.chain) B ∧ x.pc = 0x2e1170#64 ∧ readLE x.mem (bestFlag u) 8 = f ∧
        BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v
          { s with marks := hs, dirty := ∅, coins := cs } t l (withFlag W (u 11) 2#64)
          { c with view := some (p, B :: c.chain), inputs := none, count := k } depth
          (e - (C.cost (c.count + B.size) + (V.total s.dirty.card + 3 * G.fee))) x.regs x.mem ∨
      ¬C.accepts (C.after c.chain) B ∧ Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
        (fun q heap => q 10 = 0#64 ∧ q 11 = ruleErrorTable ∧
          BestAfter G V C S m₀ heap old (u 10) i v
            { s with marks := hs, dirty := ∅, coins := cs } t l (withFlag W (u 11) 4#64)
            { c with view := none, inputs := none, count := k }) x) := by
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  delta bestRanges at away
  delta bestFlag at known ⊢
  subst a₃
  best_facts
  best_turn run.check lib coins coinCode deep' a₀ (by rwa [a₁]) settled (by rwa [a₂]) view
    a₄ passes genesis (by rw [link]; decide) (by omega) with
      s₁ c₁ q₁ heap ⟨verdict, cs, k, le, rfl, yes, no⟩
  replace known := (same.read (by region)).trans known
  clear same
  by_cases ok : C.accepts (C.after c.chain) B
  · obtain rfl := yes ok
    have nil := verdict.1 ok
    clear yes no verdict
    go_run
    best_turn (run.scratch lib coins (by region) ?_ ?_).mark lib coins locks code deep ?_ ?_
      (b := 2#64) ?_ mem chain ?_ ?_ with s₂ c₂ q₂ heap ⟨rfl, hs, rfl⟩
    replace known : readLE heap (u 2 + 18446744073709551456#64) 8 = f :=
      (same.read (by region)).trans (by simp only [readMemory])
    have checked : readLE heap (u 2 + 18446744073709551440#64) 8 = 0#64 :=
      (same.read (by region)).trans (by simp only [readMemory])
    clear same
    go_run
    best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).flush rt lib coins db works type jumps
      locks code deep ?_ ?_ ?_ with s₃ c₃ q₃ heap ⟨zero, rfl, hs, rfl⟩
    replace known := (same.read (by region)).trans known
    replace checked := (same.read (by region)).trans checked
    clear same
    go_run
    go_run 6
    rw [Nat.sub_sub, Nat.sub_sub] at run
    exact .done ⟨hs, cs, k, le, .inl ⟨ok, rfl, known, run.scratch lib coins (fun _ _ => rfl) rfl
      rfl⟩⟩
  · obtain rfl := no ok
    have error := verdict.2 ok
    have some : ¬q₁ 10 = 0#64 := by rw [error]; decide
    clear yes no verdict known
    go_run
    best_turn (run.scratch lib coins (by region) ?_ ?_).mark lib coins locks code deep ?_ ?_
      (b := 4#64) ?_ mem chain ?_ ?_ with s₂ c₂ q₂ heap ⟨rfl, hs, rfl⟩
    have checked : readLE heap (u 2 + 18446744073709551440#64) 8 = ruleErrorTable :=
      (same.read (by region)).trans (by simp only [readMemory])
    clear same
    go_run
    best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).flush rt lib coins db works type jumps
      locks code deep ?_ ?_ ?_ with s₃ c₃ q₃ heap ⟨zero, rfl, hs, rfl⟩
    replace checked := (same.read (by region)).trans checked
    clear same
    go_run
    go_run
    obtain ⟨⟨now, pool, fresh, rest, -, thread, -, index⟩, held⟩ := run
    delta bestRanges at now pool
    refine Leads.mono ?_ fun x back => ⟨hs, cs, k, le, .inr ⟨ok, back⟩⟩
    go_run
    go_return
    exact ⟨trivial, trivial, fresh, index, held⟩

end BtcLean.Impl.ISA.RV64.Chain
