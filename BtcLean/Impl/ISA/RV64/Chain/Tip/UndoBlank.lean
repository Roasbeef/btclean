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
  {own us : List (Word × Nat)} {mid heap : Memory} {post : State → Prop} {a : Word}

/-- The registers while the program has the block at `s`. The register S4 has the value `g`.
This is first the address of the verdict and then the result of the function. The register S5 has
the value `w`. This is first the address of the pool for the transactions of disconnected blocks. -/
def UndoRegs (K : ChainPlace) (w cell : Word) (r : Nat → Word) (e s g : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 912#64 ∧ u 8 = s ∧ u 18 = K.state ∧ u 19 = e ∧ u 20 = g ∧ u 21 = w ∧
    u 22 = cell ∧ u 23 = s + 56#64 ∧ Keeps [3, 4] u r

/-- The memory of the block stays a block of the allocator when the program writes into it. -/
private theorem blank_live (live : H.block mid s 168) (nonzero : s ≠ 0#64)
    (own : H.Owned mid s 168) (step : Changes [(s, 168)] mid heap) : H.block heap s 168 :=
  (Since.changes step (List.forall_mem_singleton.mpr own)).blocks _ _ (Nat.succ_pos _) nonzero live
    fun _ mem => nomatch mem

/-- The program clears one of the two hashes in the header of the block. -/
private theorem blank_hash
    (state : UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64)
    (deep : Owned p.readable p.writable 16 (undoDeep r)) (u2 : u 2 = r 2 - 912#64)
    {ret : Word} (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (u10 : u 10 = s + 60#64 ∨ u 10 = s + 92#64) (u11 : u 11 = 0#64) (u12 : u 12 = 32#64)
    (next : ∀ q heap, q 2 = u 2 → Keeps saved q u →
      UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n heap →
        H.block heap s 168 → Copy mid heap s s 60 → Copy mid heap (s + 124#64) (s + 124#64) 44 →
          Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨396960#64, u, mid⟩ post := by
  subst u1
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := id state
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
  have used : ∀ q ∈ [(a, 32), (u 2 - 4096#64, 4096)], H.Owned mid q.1 q.2 :=
    List.forall_mem_cons.mpr ⟨used_part mine.1 part, List.forall_mem_singleton.mpr
      (used_part (run.run.node.owned _ (.head _)) low)⟩
  refine next q heap q2 saves (state.aside (as := [(s, 168)]) (.changes step used) same ?_)
    ((Since.changes step used).blocks _ _ (Nat.succ_pos _) nonzero live fun _ mem => nomatch mem)
    (off (t := (s, 60)) (by region) one) (off (t := (s + 124#64, 44)) (by region) two)
  exact List.forall_mem_cons.mpr ⟨.inr ⟨_, .head _, part⟩, List.forall_mem_singleton.mpr
    (.inl low)⟩

/-- The first seven words of the new memory. -/
def BlankFront (s : Word) (m : Memory) : Prop :=
  readLE m s 8 = 13505664#64 ∧ readLE m (s + 8#64) 8 = 0#64 ∧ readLE m (s + 16#64) 8 = 0#64 ∧
    readLE m (s + 24#64) 8 = 0#64 ∧ readLE m (s + 32#64) 8 = 0#64 ∧
      readLE m (s + 40#64) 8 = 0#64 ∧ readLE m (s + 48#64) 8 = 4294967297#64

/-- They survive a step that keeps them. -/
private theorem BlankFront.copied (h : BlankFront s mid) (copy : Copy mid heap s s 60) :
    BlankFront s heap := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

private theorem hashes_apart (s : Word) : s + 60#64 ≠ s + 92#64 ∧ s + 92#64 ≠ s + 124#64 := by
  constructor <;> intro h <;> bv_decide

/-- The registers while the program writes the block. -/
private def BlankRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e s : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 912#64 ∧ u 8 = s ∧ u 18 = K.state ∧ u 19 = e ∧ u 20 = T.verdict ∧ u 21 = T.pool ∧
    u 22 = cell ∧ Keeps [3, 4] u r

set_option maxRecDepth 65536 in
/-- The program writes the first words and clears the hashes twice. -/
private theorem blank_first (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : OpenedRegs K T cell r e u)
    (u10 : u 10 = s)
    (next : ∀ q heap, BlankRegs K T cell r e s q → q 9 = s + 92#64 → q 23 = s + 56#64 →
      q 25 = s + 60#64 → q 26 = s + 124#64 →
        UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n heap →
          H.block heap s 168 → BlankFront s heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 252#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 122#64, u, mid⟩ post := by
  have ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨off, off'⟩ := hashes_apart s
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (undoDeep r) := by region
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(s, 168)] mid fin ∧ BlankFront s fin)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
      fun fin ⟨step, front⟩ => ?_
  have live := blank_live live nonzero (state.1.owned (b := (s, 168)) (.head _)) step
  have state := state.stored (as := [(s, 168)]) step
    (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 182#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy _ => ?_
  have front := front.copied copy
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 206#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy _ => ?_
  have front := front.copied copy
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  rw [ite_eq_right off]
  rv_run code'
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 232#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy _ => ?_
  have front := front.copied copy
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  rw [ite_eq_right off']
  rv_run code'
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 252#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy _ => ?_
  have front := front.copied copy
  exact next q heap ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) state live front

/-- The three words of the vector of transactions. -/
private def BlankBack (s : Word) (m : Memory) : Prop :=
  readLE m (s + 136#64) 8 = 0#64 ∧ readLE m (s + 144#64) 8 = 0#64 ∧
    readLE m (s + 152#64) 8 = 0#64

private theorem BlankBack.copied (h : BlankBack s mid)
    (copy : Copy mid heap (s + 124#64) (s + 124#64) 44) : BlankBack s heap := by
  obtain ⟨w0, w1, w2⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact⟩

/-- The block without transactions. -/
private theorem blank_block (block : Owned p.readable p.writable 16 (s, 168))
    (front : BlankFront s heap) (back : BlankBack s heap) : BlankBlock p s heap := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := front
  obtain ⟨b0, b1, b2⟩ := back
  exact ⟨by region, w0, fun j lt => match j, lt with
    | 0, _ => w1
    | 1, _ => w2
    | 2, _ => w3
    | 3, _ => w4
    | 4, _ => w5, w6, fun j lt => match j, lt with
    | 0, _ => b0
    | 1, _ => b1
    | 2, _ => b2⟩

set_option maxRecDepth 65536 in
/-- The program writes an empty block, and it calls `ReadBlockFromDisk`. -/
private theorem blank_second (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : BlankRegs K T cell r e s u)
    (u9 : u 9 = s + 92#64) (u23 : u 23 = s + 56#64) (u25 : u 25 = s + 60#64)
    (u26 : u 26 = s + 124#64) (front : BlankFront s mid)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q →
      q 1 = coreRV64DisconnectTipBase + 384#64 → q 10 = K.manager → q 11 = s + 56#64 → q 12 = e →
        BlankBlock p s heap →
        UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n heap →
          H.block heap s 168 → Leads p lib ⟨1232136#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 252#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨off, off'⟩ := hashes_apart s
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have deep : Owned p.readable p.writable 16 (undoDeep r) := by region
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := front
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(s, 168)] mid fin ∧ BlankFront s fin ∧
    BlankBack s fin) ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩
        fun fin ⟨step, front, back⟩ => ?_
  have live := blank_live live nonzero (state.1.owned (b := (s, 168)) (.head _)) step
  have state := state.stored (as := [(s, 168)]) step
    (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 292#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inl (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy copy' => ?_
  have front := front.copied copy
  have back := back.copied copy'
  clear copy copy'
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  rw [ite_eq_right off']
  rv_run code'
  refine blank_hash
    (ret := coreRV64DisconnectTipBase + 312#64) state block live nonzero deep (by rv_fact)
    (by rv_fact; rfl) (by decide) (.inr (by rv_fact)) (by rv_fact) (by rv_fact)
      fun q heap q2 saves state live copy copy' => ?_
  have front := front.copied copy
  have back := back.copied copy'
  clear copy copy'
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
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
  have state := state.stored (as := [(s, 168)]) step
    (List.forall_mem_singleton.mpr ⟨by region, _, .head _, .refl⟩)
  exact next _ fin ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact; rfl) (by rv_fact) (by rv_fact) (by rv_fact)
      (blank_block block front back) state live

/-- The program writes an empty block into the new memory at `s`, and it calls
`ReadBlockFromDisk`. -/
theorem leads_undoBlank (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n mid)
    (block : Owned p.readable p.writable 16 (s, 168)) (live : H.block mid s 168)
    (nonzero : s ≠ 0#64) (regs : OpenedRegs K T cell r e u)
    (u10 : u 10 = s)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q →
      q 1 = coreRV64DisconnectTipBase + 384#64 → q 10 = K.manager → q 11 = s + 56#64 → q 12 = e →
        BlankBlock p s heap →
        UndoState p lib H C K T cell r m i V R ts us f V ((s, 168) :: own) n heap →
          H.block heap s 168 → Leads p lib ⟨1232136#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 122#64, u, mid⟩ post :=
  blank_first entry state block live nonzero regs u10
    fun _ _ regs u9 u23 u25 u26 state live front =>
      blank_second entry state block live nonzero regs u9 u23 u25 u26 front next

end BtcLean.Impl.ISA.RV64.Chain
