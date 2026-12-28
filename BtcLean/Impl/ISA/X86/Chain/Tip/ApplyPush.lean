import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceStep
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyLend

/-!
  # Core's `ConnectTip` on x86-64 adds the block to the list of connected blocks

  Checked claims:
  * `leads_pushFill`: the program stores the block in the empty record at the end of the list.
  * `leads_pushRoom`: the list has room for a new empty record.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t w a E mode code : Word}
  {c k z n cap : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program stores the block in the empty record at the end of the list. -/
theorem leads_pushFill
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (trace : TraceAt (user p) H T.trace a cap xs mid) (real : b ≠ 0#64)
    (place : E = a + BitVec.ofNat 64 (24 * xs.length))
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → q 5 = r 4 - 8#64 → q 13 = w → q 0 = E + 24#64 →
      q 2 = T.trace → Forward q → readLE heap (r 4 - 1456#64) 8 = T.trace →
        readLE heap (r 4 - 1424#64) 8 = a + BitVec.ofNat 64 (24 * cap) →
          EntryVector (user p) H T.trace a (3 * cap) (recordWords (xs ++ [⟨e, b, t, 1⟩])) heap →
            ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
              (traceParts T.trace a cap ++ applyParts r) n heap →
                Leads p lib ⟨if E + 24#64 = a + BitVec.ofNat 64 (24 * cap) then
                  coreAMD64ConnectTipBase + 3653#64 else coreAMD64ConnectTipBase + 2946#64,
                    q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2837#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have object := trace.object
  have ⟨fit, small, first, last, edge, one, two, three, slot, part⟩ := trace.slot place
  have gap := trace.gap.mono_right part
  have frame := kept.frame
  have entry' := kept.entry
  have count := kept.count
  have traced := kept.trace
  have block := kept.block
  have verdict := kept.verdict
  have df := kept.forward
  have header : Owned (reads p) (writes p) 8 (T.trace, 24) := object
  have cells : Owned (reads p) (writes p) 8 (E, 24) := slot
  x_run code'
  x_run code'
  rw [ite_eq_right real]
  x_run code'
  refine leads_pause (known := fun fin => Changes [(E, 24)] mid fin ∧ readLE fin E 8 = e ∧
    readLE fin (E + 8#64) 8 = b ∧ readLE fin (E + 16#64) 8 = t)
      ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro fin ⟨step, one, two, three⟩
  have filled := trace.filled (h := ⟨e, b, t, 1⟩) place step one two three
  obtain ⟨headApart, apart⟩ : Apart (T.trace, 24) (applyLow r) ∧
      Apart (a, 8 * (3 * cap)) (applyLow r) := by
    have ⟨⟨_, _, _, run⟩, _⟩ := id state
    have off := (List.pairwise_cons.mp run.off).2
    have cross := (List.pairwise_append.mp (List.pairwise_append.mp off).1).2.2
    exact ⟨cross _ (by simp) _ (by simp), cross _ (by simp) _ (by simp)⟩
  have state := state.stored step (List.forall_mem_singleton.mpr
    ⟨show RV64.Span (writes p) E 24 from cells.write, (a, 8 * (3 * cap)), by simp, part⟩)
  have copy : Copy mid fin (r 4 - 1480#64) (r 4 - 1480#64) 64 := changes_copy step
    (List.forall_mem_singleton.mpr (apart.mono part))
  replace kept := kept.copied (q := u) (fun _ _ => rfl) kept.forward copy
  have edge : readLE fin (T.trace + 16#64) 8 = a + BitVec.ofNat 64 (24 * cap) :=
    filled.edge.trans (by rw [show 8 * (3 * cap) = 24 * cap by omega])
  have last' : readLE fin (T.trace + 8#64) 8 = E + 24#64 := by
    x_fact
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have traced : readLE fin (r 4 - 1456#64) 8 = T.trace := kept.trace
  x_run code'
  have low : H.Owned fin (r 4 - 1480#64) 64 := state.owned (b := applyLow r) (by simp)
  have state := state.store (a := r 4 + 18446744073709550192#64)
    (v := a + BitVec.ofNat 64 (24 * cap)) (by simp) (by region) (by region)
  obtain ⟨saved, at_s⟩ : ∃ x, x = Btcd.RiscV.storeLE 8 fin (r 4 + 18446744073709550192#64)
      (a + BitVec.ofNat 64 (24 * cap)) := ⟨_, rfl⟩
  rw [← at_s] at state ⊢
  have inside : Part (r 4 + 18446744073709550192#64, 8) (applyLow r) := by region
  have stored : Changes [(r 4 + 18446744073709550192#64, 8)] fin saved := by
    rw [at_s]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  have filled : EntryVector (user p) H T.trace a (3 * cap)
      (recordWords (xs ++ [⟨e, b, t, 1⟩])) saved :=
    filled.past (.changes stored (List.forall_mem_singleton.mpr (used_part low inside)))
      (List.forall_mem_singleton.mpr (headApart.symm.mono inside))
      (List.forall_mem_singleton.mpr (apart.symm.mono inside))
      (List.forall_mem_nil _)
  refine next _ _ saved (by x_fact) (by x_fact) (by have := kept.verdict; x_fact) (by x_fact)
    (by x_fact) (by have := kept.forward; unfold Forward; x_fact) (by rw [at_s]; x_fact)
    (by rw [at_s]; x_fact) filled state

set_option maxRecDepth 65536 in
/-- The list has room for a new empty record. -/
theorem leads_pushRoom
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ applyParts r) n mid)
    (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64) (df : Forward u)
    (trace : EntryVector (user p) H T.trace a (3 * cap)
      (recordWords (xs ++ [⟨e, b, t, 1⟩])) mid)
    (space : xs.length + 2 ≤ cap) (place : E = a + BitVec.ofNat 64 (24 * xs.length))
    (u0 : u 0 = E + 24#64) (u2 : u 2 = T.trace) (held : f.held = some ⟨e, b, t, 1⟩)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → q 5 = r 4 - 8#64 → q 13 = u 13 → Forward q →
      ApplyState p lib H C K T fs r m V R ts { i with news := i.news + 1 } mode code us
        { f with held := none } W (applyParts r) n heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 1325#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2946#64, u, g, mid, fs⟩ post := by
  have ⟨_, later⟩ := state.base entry.ready.later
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
  have own : Owned (reads p) (writes p) 8 (E + 24#64, 24) :=
    after ▸ owned_record trace.own (by omega)
  have header : Owned (reads p) (writes p) 8 (T.trace, 24) := object
  x_run code' 1325
  refine leads_pause (known := fun fin => Changes [(E + 24#64, 24), (T.trace + 8#64, 8)] mid fin ∧
    readLE fin (E + 24#64) 8 = 0#64 ∧ readLE fin (E + 24#64 + 8#64) 8 = 0#64 ∧
      readLE fin (E + 24#64 + 16#64) 8 = 0#64 ∧
        readLE fin (T.trace + 8#64) 8 = E + 24#64 + 24#64)
      ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro fin ⟨step, one, two, three, last⟩
  have state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨own.write, (a, 8 * (3 * cap)), by simp, part⟩,
      show RV64.Span (writes p) (T.trace + 8#64) 8 by region, (T.trace, 24), by simp, by region⟩)
  exact next _ _ fin (by x_fact) (by x_fact) (by x_fact) (by unfold Forward; x_fact)
    (state.give entry held rfl
      (TraceAt.added trace (by omega) (by rw [size]; exact after) step one two three last))

end BtcLean.Impl.ISA.X86.Chain
