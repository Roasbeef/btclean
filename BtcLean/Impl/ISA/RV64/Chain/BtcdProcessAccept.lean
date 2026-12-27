import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessDone
import BtcLean.Impl.ISA.RV64.Chain.ProcessAccept
import BtcLean.Impl.ISA.RV64.Chain.ProcessEnds

/-!
  # btcd's ProcessBlock with a block whose parent is known

  Checked claims:
  * `leads_processAccept`: the function calls maybeAcceptBlock. If no orphan waits for the block,
    then the function returns the result.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k cost : Nat} {back x fl p d g w : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop} {bs : List BtcLean.Block}

/-- A 32-bit load keeps the lowest flag. -/
private theorem flag_low (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 a) &&& 1#64 = a &&& 1#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The database has the parent. The blocks `bs` are those up to the parent. -/
theorem leads_processAccept
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (math : BigArithmetic G)
    (deep : G.deep + 1592 ≤ depth) (deep' : C.deep + 1080 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 296#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (context : ContextGiven G C S H.b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers
      0#64 0#64 (fun _ _ => true) (· = .none))
    (block : NewBlock G C S c.stored x bxs B)
    (verdict : SanityVerdict C.pow.powLimit B.header true times none) (lends : Lends G C S H.b x B)
    (shown : Shown G.p.readable 1 (S.data x, 1)) (text : Text G S p B.header.hash.bytes)
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (few : bs.length + 1 < 2 ^ 27) (few' : c.chain.length < 2 ^ 27)
    (slow : fl &&& 1#64 = 0#64)
    (none : ∀ K' y B', P K' = some (y, B') → B'.header.prevBlockHash ≠ B.header.hash)
    (cheap : ∀ j ≤ c.count + 2 * B.size,
      joinCost G V C B c.count k s.dirty.card bs c.chain j ≤ cost)
    (le : cost + 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2ea1c6#64, q, m⟩ (ProcessEnds G V C O S H times c depth back x fl T P B
      fun bs => KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs) := by
  have lib := libs.best.index
  have coins := libs.best.coins
  have parts := process_parts h.code.block
  have main := h.run
  have run := main.run
  obtain ⟨-, chain, block', flags, -, -, -⟩ := main.slots
  hold_facts
  go_run
  refine (h.scratch (heap := m) lib coins libs.orphans (fun _ _ => rfl) (by
    simp only [↓readPut]
    exact top.symm) (by simp only [↓readPut])).go fun h => ?_
  refine h.accept libs given math deep deep' frame lock parent context block lends shown first few
    few' ?_ ?_ ?_ ?_ cheap (by omega) (fun q' heap error reason stop => ?_)
      fun N s' t' c' W' f' T' ms' k' q' heap taken next place stop => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
    rwa [flag_low]
  · simp only [↓readPut]
    rfl
  · simp only [↓readPut]
    have parts := process_parts stop.code.block
    have run := stop.run
    hold_facts
    go_run
    go_run 12
    refine .done (ProcessStop.ends .accept rfl (stop.scratch (heap := _) lib coins libs.orphans ?_
      ?_ ?_) ?_)
    · dsimp only
      region
    · rfl
    · rfl
    · simp only [readMemory]
      exact .refused (i := c.count) le_rfl parent verdict block.body reason
  · simp only [↓readPut]
    have inputs : NewInputs G H.entry.mem S (S.keep heap N) N :=
      .keep taken.inputs fun r mem => run.now.newer (taken.news r mem)
    replace next : HoldNext G H _ _ := ⟨next.base, next.fresh, next.ends⟩
    have parts := process_parts stop.code.block
    replace run := stop.run
    hold_facts
    rcases taken.answer with nil | ⟨error, bad⟩
    · go_run 16
      refine (leads_processDone stop libs (given.more taken.inputs) (by omega) frame spill place
        (taken.inputs.text text) none (by omega)).mono fun o ⟨at_, one, two, stop⟩ => ?_
      refine ⟨.done, _, N, _, _, _, s', t', W', c', ms', os, f', T', k', P, at_, inputs, next,
        stop.less (Nat.zero_le _), ?_⟩
      rw [one, two]
      exact .joined parent verdict taken.passes taken.stored taken.head taken.heads taken.chain
        (.inl rfl)
    · go_run
      go_run 12
      refine .done ⟨.accept, _, N, _, _, _, s', t', W', c', ms', os, f', T', k', P, rfl, inputs,
        next, (stop.scratch (heap := _) lib coins libs.orphans ?_ ?_ ?_).less (Nat.zero_le _), ?_⟩
      · dsimp only
        region
      · rfl
      · rfl
      · simp only [readMemory]
        exact .joined parent verdict taken.passes taken.stored taken.head taken.heads taken.chain
          (.inr ⟨rfl, bad⟩)

end BtcLean.Impl.ISA.RV64.Chain
