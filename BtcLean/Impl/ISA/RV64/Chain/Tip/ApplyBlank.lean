import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCached
import BtcLean.Impl.ISA.RV64.Chain.Tip.BlankWords
import BtcLean.Impl.ISA.SameStore

/-!
  # The empty block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_blankOpen`: if the caller gave no block, the program requests memory for one.
  * `leads_blankFirst`, `leads_blankAgain`: it writes the first words and clears the two hashes
    twice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e s mode code : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- The block is apart from the variables of the program. -/
theorem blank_word
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) : Apart (s, 168) (r 2 - 1736#64, 8) :=
  have ⟨⟨_, _, _, run⟩, _⟩ := state
  have wide : Apart (s, 168) (applyWords r) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp run.off).2).1 _ (by simp)
  wide.mono_right (by region)

/-- The program clears one of the two hashes in the header of the block. The variable at
`r 2 - 1736` stays. -/
theorem leads_blankHash
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) (later : Later p m0 mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64)
    (deep : Owned p.readable p.writable 16 (applyDeep r)) (u2 : u 2 = r 2 - 1760#64)
    {ret : Word} (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (u10 : u 10 = s + 60#64 ∨ u 10 = s + 92#64) (u11 : u 11 = 0#64) (u12 : u 12 = 32#64)
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W ((s, 168) :: applyParts r) n
        heap → Later p m0 heap → H.block heap s 168 → Copy mid heap s s 60 →
          Copy mid heap (s + 124#64) (s + 124#64) 44 →
            Copy mid heap (r 2 - 1736#64) (r 2 - 1736#64) 8 →
              Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨396960#64, u, mid⟩ post := by
  subst u1
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := id state
  have ⟨host, _⟩ := run.saved
  have mine := run.mine (b := (s, 168)) (.head _)
  have gap : Apart (applyDeep r) (s, 168) := mine.2 _ (.head _)
  have word := blank_word state
  obtain ⟨a, at_, part, one, two, write⟩ : ∃ a, u 10 = a ∧ Part (a, 32) (s, 168) ∧
      Apart (a, 32) (s, 60) ∧ Apart (a, 32) (s + 124#64, 44) ∧
        Owned p.readable p.writable 4 (a, 32) := by
    rcases u10 with at_ | at_ <;> exact ⟨_, at_, by region, by region, by region, by region⟩
  have low : Part (u 2 - 4096#64, 4096) (applyDeep r) := by
    rw [u2]
    region
  refine leads_after (leads_clear (n := 32) (be := 4) host.bytes link (by rw [u2]; region) u12 u11
    (by decide) (at_ ▸ write) (at_ ▸ (gap.mono low).mono_right part)) host.keep
      fun q heap q2 saves step _ same => ?_
  rw [at_] at step
  have off {t : Word × Nat} (inner : Part t (s, 168)) (apart : Apart (a, 32) t) :
      Copy mid heap t.1 t.1 t.2 := changes_copy step (List.forall_mem_cons.mpr ⟨apart,
        List.forall_mem_singleton.mpr ((gap.mono low).mono_right inner)⟩)
  have used : ∀ q ∈ [(a, 32), (u 2 - 4096#64, 4096)], H.Owned mid q.1 q.2 :=
    List.forall_mem_cons.mpr ⟨used_part mine.1 part, List.forall_mem_singleton.mpr
      (used_part (run.run.node.owned _ (.head _)) low)⟩
  refine next q heap (q2.trans u2) saves (state.aside (.changes step used) same ?_)
    (later.frozen same)
    ((Since.changes step used).blocks _ _ (Nat.succ_pos _) nonzero live fun _ mem => nomatch mem)
    (off (t := (s, 60)) (by region) one) (off (t := (s + 124#64, 44)) (by region) two)
      (changes_copy step (List.forall_mem_cons.mpr ⟨word.mono part,
        List.forall_mem_singleton.mpr (by rw [u2]; region)⟩))
  exact List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, part⟩, List.forall_mem_singleton.mpr
    (.inl low)⟩

/-- The registers while the program writes the block. -/
def BlankRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e s : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 8 = K.state ∧ u 18 = s ∧ u 20 = e ∧ u 21 = T.verdict ∧
    u 23 = T.trace ∧ u 24 = T.pool ∧ u 25 = cell ∧ Keeps [3, 4] u r

/-- Prove `BlankRegs` for the registers after some instructions. -/
macro (name := blankRegsTactic) "blank_regs" : tactic => `(tactic| exact ⟨by rv_fact,
  by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
  by rv_keeps⟩)

/-- The program requests memory for a block. -/
theorem leads_blankOpen
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid) (later : Later p m0 mid)
    (regs : ApplyEarly K T cell r e u) (null : x = 0#64)
    (next : ∀ q heap s, ApplyEarly K T cell r e q → q 10 = s → s ≠ 0#64 →
      Owned p.readable p.writable 16 (s, 168) → H.block heap s 168 →
        ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
          ⟨V.active, none, none, []⟩ V ((s, 168) :: applyParts r) (c + units 168) heap →
            Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1216#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 122#64, u, mid⟩ post := by
  have room : applyRoom c z = units 168 + units (48 * (z + 1)) + 40 * c := rfl
  subst null
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have given := entry.given
  have ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := regs
  have ⟨first, second⟩ := state.pair entry
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have keep := host.keep
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  rv_run code'
  rv_heap (leads_new (n := 168) entry.cover.heaps (some := Nat.succ_pos _)
    (small := by decide) (room := state.1.left (total := applyRoom c z) entry.ready.room
      (by omega))) with q out same kept grant
  have low : Part (r 2 - 1760#64 - 4096#64, 4096) (applyDeep r) := by region
  have state' : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V ((q 10, 168) :: applyParts r) (c + units 168) out := by
    refine ⟨state.1.grant grant same (List.forall_mem_singleton.mpr low), ?_⟩
    obtain ⟨⟨_, _, _, run⟩, reason⟩ := state
    exact reason.settled (run.still (as := applyParts r) (X := []) (.grant grant) (by simp)
      (List.forall_mem_singleton.mpr (.inl low)))
  have ⟨⟨host, _⟩, later⟩ := state'.base entry.ready.later
  have block := granted_own grant
  exact next q out _ (by apply_early) rfl (host.live (by region)) block grant.live state' later

set_option maxRecDepth 65536 in
/-- The program writes the first words and clears the hashes. -/
theorem leads_blankFirst
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) (later : Later p m0 mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : ApplyEarly K T cell r e u) (u10 : u 10 = s)
    (next : ∀ q heap, BlankRegs K T cell r e s q → q 27 = s + 92#64 → q 26 = s + 56#64 →
      q 19 = s + 60#64 →
        ApplyState p lib H C K T cell r m V R ts i mode code us f W ((s, 168) :: applyParts r) n
          heap → Later p m0 heap → H.block heap s 168 → BlankFront s heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 1300#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1216#64, u, mid⟩ post := by
  have ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := regs
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (applyDeep r) := by region
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(s, 168)] mid fin ∧ BlankFront s fin)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
      fun fin ⟨step, front⟩ => ?_
  have live := blank_live live nonzero (state.1.owned (b := (s, 168)) (.head _)) step
  have state := state.stored step (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1276#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy _ _ => ?_
  have front := front.copied copy
  clear copy
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1300#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy _ _ => ?_
  have front := front.copied copy
  clear copy
  exact next q heap (by blank_regs) (by rv_fact) (by rv_fact) (by rv_fact) state later live front

set_option maxRecDepth 65536 in
/-- The program clears the hashes once more. -/
theorem leads_blankAgain
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W
      ((s, 168) :: applyParts r) n mid) (later : Later p m0 mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : BlankRegs K T cell r e s u) (u27 : u 27 = s + 92#64)
    (u26 : u 26 = s + 56#64) (u19 : u 19 = s + 60#64) (front : BlankFront s mid)
    (next : ∀ q heap, BlankRegs K T cell r e s q → q 9 = s + 92#64 → q 26 = s + 56#64 →
      q 19 = s + 60#64 → readLE heap (r 2 - 1736#64) 8 = s + 124#64 →
        ApplyState p lib H C K T cell r m V R ts i mode code us f W ((s, 168) :: applyParts r) n
          heap → Later p m0 heap → H.block heap s 168 → BlankFront s heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 1352#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1300#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u21, u23, u24, u25, kept⟩ := regs
  have ⟨off, off'⟩ := hashes_apart s
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (applyDeep r) := by region
  have low : Span p.writable (r 2 - 1736#64) 8 := by region
  have part : Part (r 2 - 1736#64, 8) (applyWords r) := by region
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  rw [ite_eq_right off]
  rv_run code'
  have word := blank_word state
  have words := front
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := words
  refine leads_pause (known := fun fin => Changes [(r 2 - 1736#64, 8)] mid fin ∧
    readLE fin (r 2 - 1736#64) 8 = s + 124#64 ∧ BlankFront s fin) ⟨by region, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
        fun fin ⟨step, slot, front⟩ => ?_
  have live := (Since.changes step (List.forall_mem_singleton.mpr (used_part (state.1.owned
    (b := applyWords r) (by simp)) part))).blocks _ _ (Nat.succ_pos _) nonzero live
      fun _ mem => nomatch mem
  have state := state.stored step (List.forall_mem_singleton.mpr
    ⟨low, applyWords r, by simp, part⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1326#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy _ copy' => ?_
  have front := front.copied copy
  have slot : readLE heap (r 2 - 1736#64) 8 = s + 124#64 := by rv_fact
  clear copy copy'
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have word := blank_word state
  have words := front
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := words
  rv_run code'
  rw [ite_eq_right off'.symm]
  rv_run code'
  rw [store_same (by rv_fact)]
  have ⟨_, later⟩ := state.base entry.ready.later
  refine leads_blankHash (ret := coreRV64ConnectTipBase + 1352#64) state later block live nonzero
    deep
    (by rv_fact) (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state later live copy _ copy' => ?_
  exact next q heap (by blank_regs) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) state later
    live (front.copied copy)

end BtcLean.Impl.ISA.RV64.Chain
