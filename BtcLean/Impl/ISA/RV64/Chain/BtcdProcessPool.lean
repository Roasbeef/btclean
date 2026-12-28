import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessErrors
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.HoldReads
import BtcLean.Impl.ISA.RV64.Chain.HoldWork
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessRun

/-!
  # btcd's ProcessBlock looks into the orphan pool

  Checked claims:
  * `leads_processPool`: the function goes on if the pool does not have the block. Otherwise it
    returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {n os : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {back x fl p d g w : Word}
  {B : BtcLean.Block} {j : Nat} {q : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop} {K : Hash256} {P : Orphans}

set_option maxRecDepth 65536 in
/-- The database does not have the block. The function looks into the map of the orphans. -/
theorem leads_processPool
    (h : ProcessRun G V C S H n s t l W c depth e back x fl p B j q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (code : ProcessCode G C O m)
    (pool : O.holds S H.base H.b os P) (kept : ∀ r ∈ os, r ∈ H.kept)
    (deep : G.deep + 552 ≤ depth) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 224#64, 24))
    (text : Text G S p K.bytes) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2edbd2#64, q, m⟩ fun o =>
      ProcessRun G V C S H n s t l W c depth (e - 2 * G.fee) back x fl p B j o.regs o.mem ∧
      (o.pc = 0x2edbf2#64 ∧ P K = none ∨
        o.pc = 0x2ee000#64 ∧ P K ≠ none ∧ ProcessRefused H.sp o.mem) := by
  have rt := libs.best.rt
  have lib := libs.best.index
  have coins := libs.best.coins
  have jumps := code.best.jumps
  have parts := process_parts code.block
  have run := h.run
  have chain := h.slots.chain
  have place := h.place
  have shown := text.shown
  have maps := given.maps
  have mapsOwn := given.mapsOwn
  have first : Shown G.p.readable 1 (p, 1) := by
    rw [K.2] at shown
    region
  hold_facts
  have here : O.holds S m H.b os P := libs.orphans.same pool fun r mem => run.quiet r (kept r mem)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).work lib coins
    (libs.orphans.find S _ m os P K ((run.scratch lib coins ?_ ?_ ?_).reads ?_ ?_ kept
      (show G.deep ≤ depth by omega) (Nat.zero_le _) ?_) ?_ ?_ ?_ here) ?_ (Nat.zero_le _)
    with [q₁, heap] answer
  replace h := h.next run (rs := [(H.sp + 8#64, 24)]) (by region) spares
  replace place := h.place
  go_run
  cases some : P K with
  | none =>
    refine .done ⟨(h.scratch lib coins (fun _ _ => rfl) ?_ ?_).less (by omega), .inl ⟨rfl, rfl⟩⟩
    · simp only [↓readPut]
      exact top.symm
    · simp only [↓readPut]
  | some o =>
    simp only [Option.isSome_some, flagWord]
    refine (h.scratch lib coins (fun _ _ => rfl) ?_ ?_).go fun h => ?_
    · simp only [↓readPut]
      exact top.symm
    · simp only [↓readPut]
    replace run := h.run
    hold_call run.stretch (rs := processErrorRanges H.sp)
      (ls := (H.sp + 136#64, 8) :: processErrorRanges H.sp) lib coins ?_ ?_
      (show 2 * G.fee ≤ e - 0 by omega) fun now => leads_processWaiting rt jumps parts
        given.best.types (show G.deep + 512 ≤ depth by omega) now frame run.top run.thread place
        text
      with [q₃, heap₃] refused
    exact .done ⟨(h.next run (by region) spares).less (by omega), .inr ⟨rfl,
      Option.some_ne_none o, refused⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
