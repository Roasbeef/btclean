import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.RV64.Chain.HoldHash
import BtcLean.Impl.ISA.RV64.Chain.HoldWork
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessSanity

/-!
  # btcd's ProcessBlock checks a block

  Checked claims:
  * `leads_processSanity`: the function goes on if checkBlockSanity accepts the block and there
    are no checkpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k : Nat} {back x fl p d g w : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function calls checkBlockSanity and looks for a checkpoint. -/
theorem leads_processSanity
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (deep : G.deep + 1160 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 296#64, 24)) (box : BlockBoxAt G S x B)
    (boxes : ∀ i < B.txs.val.length,
      bxs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i))))
    (first : Shown G.p.readable 1 (S.data x, 1)) (size : B.size < 2 ^ 32)
    (check : fl &&& 2#64 = 0#64)
    (cheap : sanityCost G Z B.txs.val ≤ e) :
    Leads G.p G.lib ⟨0x2ea0e2#64, q, m⟩ fun o =>
      (o.pc = 0x2ea1ac#64 ∧ SanityVerdict C.pow.powLimit B.header true times none ∧
        BodyChecked B ∧ readLE o.mem (H.sp + 112#64) 8 = S.data x ∧
        ProcessLater G V C O S H s t W c depth (e - sanityCost G Z B.txs.val) back x fl p B j bxs
          ms os f T k P o) ∨
      (∃ error, SanityVerdict C.pow.powLimit B.header true times error ∧
          ¬(error = none ∧ BodyChecked B)) ∧
        ProcessFails G V C O S H s t W c depth back x fl ms os f T k P o := by
  have lib := libs.best.index
  have coins := libs.best.coins
  have parts := process_parts h.code.block
  have main := h.run
  have run := main.run
  obtain ⟨-, chain, block, flags, -, -, -⟩ := main.slots
  obtain ⟨shown, field, -, params, -⟩ := given.net
  obtain ⟨shown', own', ⟨a, len, cap, limit⟩, -⟩ := params
  have clock := given.clock
  have now := clock.own
  have table := clock.table
  have object := clock.object
  hold_facts
  go_run
  refine (h.scratch (heap := m) lib coins libs.orphans (fun _ _ => rfl) ?_ ?_).sanity (a := a)
    (len := len) (cap := cap) (limit := C.pow.powLimit) lib coins libs.orphans given.sanity deep
    frame box boxes size ?_ ?_ ?_ ?_ ?_ cheap (fun ks hs' q₁ heap nil verdict body h => ?_)
      fun ks q₁ heap error table verdict bad h => ?_
  · simp only [↓readPut]
    exact top.symm
  · simp only [↓readPut]
  · simp only [↓readPut]
    exact limit
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
    rfl
  · simp only [↓readPut, check] at verdict ⊢
    have parts := process_parts h.code.block
    have points := h.code.context.points
    have main := h.run
    have run := main.run
    obtain ⟨-, chain, block, flags, -, -, -⟩ := main.slots
    have own := box.own
    hold_facts
    have shown'' := box.shown
    go_run
    go_run
    refine leads_read (a := H.sp + 112#64) (w := S.data x) (z := 8) (by simp only [readMemory])
      fun slot => ?_
    refine (h.scratch lib coins libs.orphans ?_ ?_ ?_).go fun h => ?_
    · change Changes (processScratch H.sp) _ _
      hold_stores
    · simp only [↓readPut]
      exact top.symm
    · simp only [↓readPut]
    dsimp only at h
    replace run := h.run.run
    have code := h.code
    hold_call run.work lib coins (leads_searchNone points (run.toHoldState.plain ?_ ?_ ?_
      (Nat.zero_le _) ?_) ?_ ?_ ?_) ?_ (Nat.zero_le _) with [q₂, heap₂] ⟨one, two, three⟩
    · exact given.pointsOwn
    · exact given.none
    have small : Covered [(H.sp + 8#64, 8)] (processScratch H.sp) := by region
    replace main := h.run.next run small spares
    replace h := h.next (cs := s.coins) (i := c.count) lib libs.orphans main code
    go_run
    exact .done (.inl ⟨rfl, verdict, body, Eq.trans (Same.read (by dsimp only; region) .refl) slot,
      ProcessState.later (s := s) (c := c) h le_rfl (by omega)⟩)
  · simp only [↓readPut, check] at verdict ⊢
    have parts := process_parts h.code.block
    have run := h.run
    hold_facts
    go_run
    go_run 12
    refine .done (.inr ⟨⟨error, verdict, bad⟩, .sanity, _, s.coins, c.count, rfl, le_rfl,
      ⟨?_, ?_, ?_⟩, h.scratch lib coins libs.orphans ?_ ?_ ?_⟩)
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
    · dsimp only
      region
    · rfl
    · rfl

end BtcLean.Impl.ISA.RV64.Chain
