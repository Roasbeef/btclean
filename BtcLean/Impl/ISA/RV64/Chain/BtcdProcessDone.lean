import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphansNone
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessLogs
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.HoldWork
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock has accepted a block

  Checked claims:
  * `leads_processDone`: if no orphan waits for the block, then the function writes a log line and
    returns no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k : Nat} {back x fl p d g w : Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {P : Orphans} {q : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop} {K : Hash256}

set_option maxRecDepth 65536 in
/-- The block with the hash `K` has joined the index, and no orphan waits for it. -/
theorem leads_processDone
    (h : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (deep : G.deep + 512 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 296#64, 24))
    (place : readLE m (H.sp + 136#64) 8 = p) (text : Text G S p K.bytes)
    (none : ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2ea1d6#64, q, m⟩ fun o => o.pc = 0x2ea25c#64 ∧
      readLE o.mem (H.sp + 60#64) 1 = 0#64 ∧ readLE o.mem (H.sp + 72#64) 8 = 0#64 ∧
        ProcessStop G V C O S { H with base := o.mem } s t W c depth (e - 2 * G.fee) back x fl ms
          os f T k P o.regs o.mem := by
  have lib := libs.best.index
  have coins := libs.best.coins
  have rt := libs.best.rt
  have jumps := h.code.best.jumps
  have parts := process_parts h.code.block
  have run := h.run
  obtain ⟨-, chain, block, flags, -, -, -⟩ := h.slots
  hold_facts
  go_run
  refine leads_read (a := H.sp + 136#64) (w := p) (z := 8) (by simp only [readMemory])
    fun place => ?_
  refine (h.scratch lib coins libs.orphans ?_ ?_ ?_).go fun h => ?_
  · hold_stores
  · simp only [↓readPut]
    exact top.symm
  · simp only [↓readPut]
  replace run := h.run
  have code := h.code
  have clear := given.maps
  hold_call run.work lib coins (leads_orphansNone (S := S) (os := os) (P := P) (K := K) libs.best.rt
    libs.orphans code.best.jumps code.best.index code.block ((run.toHoldState.reads ?_ ?_ (ks := os)
      (fun r mem => (h.grants r (List.mem_append_right _ mem)).1) (d := G.deep + 224) (by omega)
      (Nat.zero_le _) ?_)) ?_ rfl ?_ ?_ ?_ ?_ none) ?_ (Nat.zero_le _) with [q₁, heap] ⟨nil, nil'⟩
  · exact given.mapsOwn.part (by region)
  · exact h.pool
  replace h := h.next (cs := s.coins) (i := c.count) (rs := [(H.sp + 8#64, 24)]) lib libs.orphans
    run (by region) spares code
  replace place : readLE heap (H.sp + 136#64) 8 = p :=
    Eq.trans (Same.read (by region) .refl) place
  replace parts := process_parts code.block
  obtain ⟨lt, lo, lf, debug⟩ := given.debug
  replace run := h.run
  go_run
  hold_call run.stretch (rs := [(H.sp + 8#64, 48)]) (ls := [(H.sp + 8#64, 48), (H.sp + 136#64, 8)])
    lib coins ?_ ?_ (show 2 * G.fee ≤ e - 0 by omega) fun now => leads_processAdded rt jumps parts
      given.best.logs debug deep now frame run.top run.thread place text with [q₂, heap₂] ⟨⟩
  replace h := h.next (cs := s.coins) (i := c.count) (rs := [(H.sp + 8#64, 48)]) lib libs.orphans
    run (by region) spares code
  go_run 114
  refine .done ⟨rfl, ?_, ?_, h.scratch lib coins libs.orphans ?_ ?_ ?_⟩
  · simp only [readMemory]
    rfl
  · simp only [readMemory]
  · dsimp only
    region
  · rfl
  · rfl

end BtcLean.Impl.ISA.RV64.Chain
