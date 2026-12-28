import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessLogs
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.ProcessEnds
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessOrphan

/-!
  # btcd's ProcessBlock with a block whose parent is not known

  Checked claims:
  * `leads_processOrphan`: the function writes a log line, adds the block to the orphan pool and
    returns no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k : Nat} {back x fl p u d g w : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop}
  {behind : List BtcLean.Block → Prop}

set_option maxRecDepth 65536 in
/-- The database does not have the parent. -/
theorem leads_processOrphan
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (deep : G.deep + 512 ≤ depth)
    (deep' : O.deep ≤ depth) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 296#64, 24)) (box : BlockBoxAt G S x B)
    (boxes : ∀ i < B.txs.val.length,
      bxs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i))))
    (verdict : SanityVerdict C.pow.powLimit B.header true times none) (body : BodyChecked B)
    (text : Text G S p B.header.hash.bytes) (slot : readLE m (H.sp + 120#64) 8 = u)
    (text' : Text G S u B.header.prevBlockHash.bytes)
    (parent : c.stored B.header.prevBlockHash = none) (none : P B.header.hash = none)
    (cheap : 2 * G.fee + O.cost ≤ e) :
    Leads G.p G.lib ⟨0x2eddba#64, q, m⟩
      (ProcessEnds G V C O S H times c depth back x fl T P B behind) := by
  have rt := libs.best.rt
  have lib := libs.best.index
  have coins := libs.best.coins
  have jumps := h.code.best.jumps
  have parts := process_parts h.code.block
  obtain ⟨lt, lo, lf, info⟩ := given.best.logger
  have place := h.run.place
  have run := h.run.run
  hold_facts
  have code := h.code
  obtain ⟨-, chain, block', flags, -, -, -⟩ := h.run.slots
  hold_call run.stretch (rs := [(H.sp + 8#64, 48)])
    (ls := [(H.sp + 8#64, 48), (H.sp + 136#64, 8), (H.sp + 120#64, 8)]) lib coins ?_ ?_
    (show 2 * G.fee ≤ e by omega) fun now => leads_processLost rt jumps parts given.best.logs info
      deep now frame run.top run.thread place text slot text' with [q₁, heap] ⟨⟩
  replace h := h.next (cs := s.coins) (i := c.count) lib libs.orphans (h.run.next run
    (rs := [(H.sp + 8#64, 48)]) (by region) spares) code
  replace run := h.run.run
  replace parts := process_parts code.block
  hold_facts
  go_run
  refine (h.scratch (heap := heap) lib coins libs.orphans (fun _ _ => rfl) (by
    simp only [↓readPut]
    exact top.symm) (by simp only [↓readPut])).go fun h => ?_
  refine h.orphan lib coins libs.orphans deep' frame box boxes none ?_ ?_ ?_ (by omega)
    fun ks os' P' q' heap here others stop => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
    rfl
  simp only [↓readPut]
  replace parts := process_parts stop.code.block
  replace run := stop.run
  hold_facts
  go_run 138
  refine .done (ProcessStop.ends .orphan rfl (stop.scratch (heap := _) lib coins libs.orphans ?_
    ?_ ?_) ?_)
  · dsimp only
    region
  · rfl
  · rfl
  · simp only [readMemory]
    exact .orphan (i := c.count) le_rfl verdict body parent here others

end BtcLean.Impl.ISA.RV64.Chain
