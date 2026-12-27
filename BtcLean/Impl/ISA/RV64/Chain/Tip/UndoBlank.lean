import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoOpen

/-!
  # The empty block in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoBlank`: the program writes an empty block into the new memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s : Word} {c most n : Nat} {m0 m : Memory} {r u : Nat → Word} {i : Stage}
  {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word} {f : TipPhase}
  {own : List (Word × Nat)} {mid heap : Memory} {post : State → Prop} {a : Word}

/-- The registers while the program has the block at `s`. -/
def UndoRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e s : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 912#64 ∧ u 8 = s ∧ u 18 = K.state ∧ u 19 = e ∧ u 20 = T.verdict ∧ u 21 = T.pool ∧
    u 22 = cell ∧ u 23 = s + 56#64 ∧ Keeps [3, 4] u r

/-- The program clears one of the two hashes in the header of the block. -/
private theorem blank_hash
    (state : UndoState p lib H C K T cell r m i V R ts f V ((s, 168) :: own) n mid)
    (block : Owned p.readable p.writable 16 (s, 168))
    (deep : Owned p.readable p.writable 16 (undoDeep r)) (u2 : u 2 = r 2 - 912#64)
    (link : (u 1).toNat % 2 = 0) (u10 : u 10 = s + 60#64 ∨ u 10 = s + 92#64) (u11 : u 11 = 0#64)
    (u12 : u 12 = 32#64)
    (next : ∀ q heap, q 2 = u 2 → Keeps saved q u →
      UndoState p lib H C K T cell r m i V R ts f V ((s, 168) :: own) n heap →
        Copy mid heap s s 60 → Copy mid heap (s + 124#64) (s + 124#64) 44 → Frozen p mid heap →
          Leads p lib ⟨u 1, q, heap⟩ post) :
    Leads p lib ⟨396960#64, u, mid⟩ post := by
  obtain ⟨V', R', calm, run⟩ := state
  have ⟨host, _⟩ := run.saved
  have mine := run.mine (b := (s, 168)) (.head _)
  have gap : Apart (undoDeep r) (s, 168) := mine.2 _ (.head _)
  obtain ⟨a, at_, part, one, two, write⟩ : ∃ a, u 10 = a ∧ Part (a, 32) (s, 168) ∧
      Apart (a, 32) (s, 60) ∧ Apart (a, 32) (s + 124#64, 44) ∧
        Owned p.readable p.writable 4 (a, 32) := by
    rcases u10 with at_ | at_ <;> exact ⟨_, at_, by region, by region, by region, by region⟩
  have low : Part (u 2 - 4096#64, 4096) (undoDeep r) := by
    rw [u2]
    region
  refine leads_after (leads_clear (n := 32) (be := 4) host.bytes link (by rw [u2]; region) u12 u11
    (by decide) (at_ ▸ write) (at_ ▸ (gap.mono low).mono_right part)) host.keep
      fun q heap q2 saves step _ same => ?_
  rw [at_] at step
  have off {t : Word × Nat} (inner : Part t (s, 168)) (apart : Apart (a, 32) t) :
      Copy mid heap t.1 t.1 t.2 := changes_copy step (List.forall_mem_cons.mpr ⟨apart,
        List.forall_mem_singleton.mpr ((gap.mono low).mono_right inner)⟩)
  refine next q heap q2 saves ⟨V', R', calm, run.aside (.changes step ?_) same ?_⟩
    (off (t := (s, 60)) (by region) one) (off (t := (s + 124#64, 44)) (by region) two) same
  · exact List.forall_mem_cons.mpr ⟨used_part mine.1 part, List.forall_mem_singleton.mpr
      (used_part (run.run.node.owned _ (.head _)) low)⟩
  · exact List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, part⟩, List.forall_mem_singleton.mpr
      (.inl low)⟩

end BtcLean.Impl.ISA.RV64.Chain
