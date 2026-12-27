import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyBlank

/-!
  # The call of `ReadBlockFromDisk` in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyBlank`: if the caller gave no block, the program requests memory for one and writes
    an empty block into it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e s mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The registers when the program calls `ReadBlockFromDisk`. -/
def LoadRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e s : Word)
    (u : Nat → Word) : Prop :=
  ApplyRegs K T cell r e (s + 56#64) s u ∧ u 21 = T.verdict ∧
    u 1 = coreRV64ConnectTipBase + 1488#64 ∧ u 10 = K.manager ∧ u 11 = s + 56#64 ∧ u 12 = e

set_option maxRecDepth 65536 in
/-- The program writes the vector of transactions and clears the first hash. -/
private theorem blank_second
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) (later : Later p m0 mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : BlankRegs K T cell r e s u) (u9 : u 9 = s + 92#64)
    (u26 : u 26 = s + 56#64) (u19 : u 19 = s + 60#64)
    (slot : readLE mid (r 2 - 1736#64) 8 = s + 124#64) (front : BlankFront s mid)
    (next : ∀ q heap, BlankRegs K T cell r e s q → q 9 = s + 92#64 → q 26 = s + 56#64 →
      readLE heap (r 2 - 1736#64) 8 = s + 124#64 →
        ApplyState p lib H C K T cell r m V R ts i mode code us f W ((s, 168) :: applyParts r) n
          heap → Later p m0 heap → H.block heap s 168 → BlankFront s heap → BlankBack s heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 1396#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1352#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u21, u23, u24, u25, kept⟩ := regs
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (applyDeep r) := by region
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have word := blank_word state
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := front
  rv_run code'
  rw [store_same (by rv_fact)]
  refine leads_pause (known := fun fin => Changes [(s, 168)] mid fin ∧ BlankFront s fin ∧
    BlankBack s fin ∧ readLE fin (r 2 - 1736#64) 8 = s + 124#64) ⟨by region, ⟨by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ⟨by rv_fact,
        by rv_fact, by rv_fact⟩, by rv_fact⟩ fun fin ⟨step, front, back, slot⟩ => ?_
  have live := blank_live live nonzero (state.1.owned (b := (s, 168)) (.head _)) step
  have state := state.stored step (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1396#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy copy' copy2 => ?_
  have front := front.copied copy
  have back := back.copied copy'
  have slot : readLE heap (r 2 - 1736#64) 8 = s + 124#64 := by rv_fact
  clear copy copy' copy2
  exact next q heap (by blank_regs) (by rv_fact) (by rv_fact) slot state later live front back

set_option maxRecDepth 65536 in
/-- The program clears the second hash and calls `ReadBlockFromDisk`. -/
private theorem blank_third
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) (later : Later p m0 mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : BlankRegs K T cell r e s u) (u9 : u 9 = s + 92#64)
    (u26 : u 26 = s + 56#64)
    (slot : readLE mid (r 2 - 1736#64) 8 = s + 124#64) (front : BlankFront s mid)
    (back : BlankBack s mid)
    (next : ∀ q heap, LoadRegs K T cell r e s q → BlankBlock p s heap →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W ((s, 168) :: applyParts r) n
        heap → Later p m0 heap → H.block heap s 168 → Leads p lib ⟨1232136#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1396#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u21, u23, u24, u25, kept⟩ := regs
  have ⟨_, off'⟩ := hashes_apart s
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (applyDeep r) := by region
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  rw [ite_eq_right off'.symm]
  rv_run code'
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1418#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy copy' _ => ?_
  have front := front.copied copy
  have back := back.copied copy'
  clear copy copy'
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have fields := run.run.node.chain.fields
  have manager := run.run.node.chain.manager
  have far := (run.mine (b := (s, 168)) (.head _)).2 (K.state + 72#64, 32)
    (.tail _ (List.mem_append_left _ (.head _)))
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := front
  obtain ⟨b0, b1, b2⟩ := back
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(s, 168)] heap fin ∧ BlankFront s fin ∧
    BlankBack s fin) ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩
        fun fin ⟨step, front, back⟩ => ?_
  have live := blank_live live nonzero (state.1.owned (b := (s, 168)) (.head _)) step
  have state := state.stored step (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  exact next _ fin ⟨by apply_regs, by rv_fact, by rv_fact; rfl, by rv_fact, by rv_fact, by rv_fact⟩
    (blank_block block front back) state later live

/-- If the caller gave no block, the program writes an empty block into new memory at `s`, and it
calls `ReadBlockFromDisk`. -/
theorem leads_applyBlank
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid) (later : Later p m0 mid)
    (regs : ApplyEarly K T cell r e u) (null : x = 0#64)
    (next : ∀ q heap s, LoadRegs K T cell r e s q → BlankBlock p s heap → s ≠ 0#64 →
      ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, none, none, []⟩ V ((s, 168) :: applyParts r) (c + units 168) heap →
          Later p m0 heap → H.block heap s 168 → Leads p lib ⟨1232136#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 122#64, u, mid⟩ post :=
  leads_blankOpen entry state later regs null fun _ _ s regs u10 nonzero block live state later =>
    leads_blankFirst entry state later block live nonzero regs u10
      fun _ _ regs u27 u26 u19 state later live front =>
      leads_blankAgain entry state later block live nonzero regs u27 u26 u19 front
      fun _ _ regs u9 u26 u19 slot state later live front =>
        blank_second entry state later block live nonzero regs u9 u26 u19 slot front
          fun _ _ regs u9 u26 slot state later live front back =>
            blank_third entry state later block live nonzero regs u9 u26 slot front back
              fun q heap regs blank state later live =>
                next q heap s regs blank nonzero state later live

end BtcLean.Impl.ISA.RV64.Chain
