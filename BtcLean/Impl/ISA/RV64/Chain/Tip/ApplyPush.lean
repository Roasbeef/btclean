import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyLend

/-!
  # The new block in the list of connected blocks in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_pushFill`: the program stores the block in the empty record at the end of the list.
  * `leads_pushRoom`: the program adds a new empty record, if the list has room for it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b t g E mode code : Word}
  {c k z n cap : Nat} {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock} {post : State → Prop}

/-- The registers at the end of the function. The result is `g`. -/
def ApplyLast (cell : Word) (r : Nat → Word) (g : Word) (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 9 = g ∧ u 25 = cell ∧ Keeps [3, 4] u r

set_option maxRecDepth 65536 in
/-- The program stores the block in the empty record at the end of the list. -/
theorem leads_pushFill
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ own) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (trace : TraceAt p H T.trace a cap xs mid) (real : b ≠ 0#64)
    (place : E = a + BitVec.ofNat 64 (24 * xs.length))
    (next : ∀ q heap, ApplyLast cell r g q → q 15 = E + 24#64 →
      q 18 = a + BitVec.ofNat 64 (24 * cap) → q 23 = T.trace →
        EntryVector p H T.trace a (3 * cap) (recordWords (xs ++ [⟨e, b, t, 1⟩])) heap →
          ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
            (traceParts T.trace a cap ++ own) n heap → Later p m0 heap →
              Leads p lib ⟨coreRV64ConnectTipBase + 2310#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2260#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have object := trace.object
  have ⟨fit, small, first, last, edge, one, two, three, slot, part⟩ := trace.slot place
  have gap := trace.gap.mono_right part
  rv_run code'
  rv_run code'
  rw [ite_eq_right real]
  rv_run code' 2306
  refine leads_pause (known := fun fin => Changes [(E, 24)] mid fin ∧ readLE fin E 8 = e ∧
    readLE fin (E + 8#64) 8 = b ∧ readLE fin (E + 16#64) 8 = t)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨step, one, two, three⟩
  have filled := trace.filled (h := ⟨e, b, t, 1⟩) place step one two three
  replace state := state.stored step (List.forall_mem_singleton.mpr
    ⟨slot.write, (a, 8 * (3 * cap)), by simp, part⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have edge : readLE fin (T.trace + 16#64) 8 = a + BitVec.ofNat 64 (24 * cap) :=
    filled.edge.trans (by rw [show 8 * (3 * cap) = 24 * cap by omega])
  rv_run code' 2310
  exact next _ fin ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
    (by rv_fact) filled state later

set_option maxRecDepth 65536 in
/-- The list has room for a new empty record. -/
theorem leads_pushRoom
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ own) n mid)
    (later : Later p m0 mid) (regs : ApplyLast cell r g u)
    (trace : EntryVector p H T.trace a (3 * cap) (recordWords (xs ++ [⟨e, b, t, 1⟩])) mid)
    (space : xs.length + 2 ≤ cap) (place : E = a + BitVec.ofNat 64 (24 * xs.length))
    (u15 : u 15 = E + 24#64) (u18 : u 18 = a + BitVec.ofNat 64 (24 * cap)) (u23 : u 23 = T.trace)
    (held : f.held = some ⟨e, b, t, 1⟩)
    (next : ∀ q heap, ApplyLast cell r g q → ApplyState p lib H C K T cell r m V R ts
      { i with news := i.news + 1 } mode code us { f with held := none } W own n heap →
        Leads p lib ⟨coreRV64ConnectTipBase + 1096#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2310#64, u, mid⟩ post := by
  have ⟨u2, u9, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have object := trace.object
  have small := trace.small
  unfold largeLimit at small
  have size : (xs ++ [(⟨e, b, t, 1⟩ : TipBlock)]).length = xs.length + 1 := by simp
  have after : E + 24#64 = a + BitVec.ofNat 64 (24 * (xs.length + 1)) := by
    rw [place, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have part : Part (E + 24#64, 24) (a, 8 * (3 * cap)) := after ▸ part_slice (by omega)
  have gap := trace.gap.mono_right part
  have own : Owned p.readable p.writable 8 (E + 24#64, 24) :=
    after ▸ owned_record trace.own (by omega)
  have other : ¬E + 24#64 = a + BitVec.ofNat 64 (24 * cap) :=
    after ▸ place_ne (by omega) (by omega)
  rv_run code'
  rw [ite_eq_right other]
  rv_run code' 1096
  refine leads_pause (known := fun fin => Changes [(E + 24#64, 24), (T.trace + 8#64, 8)] mid fin ∧
    readLE fin (E + 24#64) 8 = 0#64 ∧ readLE fin (E + 24#64 + 8#64) 8 = 0#64 ∧
      readLE fin (E + 24#64 + 16#64) 8 = 0#64 ∧
        readLE fin (T.trace + 8#64) 8 = E + 24#64 + 24#64)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨step, one, two, three, last⟩
  have object := object.write
  replace state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨own.write, (a, 8 * (3 * cap)), by simp, part⟩, by region, (T.trace, 24), by simp,
      by region⟩)
  exact next _ fin ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (state.give entry held rfl
    (TraceAt.added trace (by omega) (by rw [size]; exact after) step one two three last))

end BtcLean.Impl.ISA.RV64.Chain
