import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoCall

/-!
  # The block and the coin view in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoRead`: the program reads the block of the tip from a file, and it creates a coin view
    on top of the set of coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s : Word} {c most n : Nat} {m0 m mid : Memory} {r u : Nat → Word}
  {i : Stage} {V : ChainView} {R ts us : List (Word × Nat)} {xs : List Word} {post : State → Prop}

/-- The program has the block at `s` and `k` references to it. -/
abbrev undoHeld (e s : Word) (k : Nat) : Option TipBlock := some ⟨e, s + 56#64, s, k⟩

/-- The coin view in the frame shows the coins after the chain `ys`. -/
abbrev undoLayer (r : Nat → Word) (ys : List Word) : Option CoinLayer :=
  some ⟨(undoView r).1, some ys⟩

set_option maxRecDepth 65536 in
/-- The program reads the block of the tip, and it creates a coin view. -/
theorem leads_undoRead (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us ⟨V.active, none, none, []⟩ V
      ((s, 168) :: tipUndoRanges r) (units 168) mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u)
    (u1 : u 1 = coreRV64DisconnectTipBase + 384#64) (u10 : u 10 = K.manager)
    (u11 : u 11 = s + 56#64) (u12 : u 12 = e)
    (blank : BlankBlock p s mid) (live : H.block mid s 168)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q → q 9 = (undoView r).1 →
      UndoState p lib H C K T cell r m i V R ts us
        ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V
          (undoRest r) (units 168 + c + c + c + c) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 418#64, q, heap⟩ post) :
    Leads p lib ⟨1232136#64, u, mid⟩ post := by
  have total : undoRoom c most = units 168 + 24 * c + most * c := rfl
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have member : e ∈ V.active := by rw [entry.active]; simp
  refine leads_undoCall entry (as := []) (X := [(s, 168)])
    (bs := tipUndoRanges r) state regs u1 (by decide) (by omega)
      (fun V' R' calm ready => entry.calls.loads ready rfl live blank entry.tip
        (.inl (calm.1 ▸ member)) u10 u11 u12) (fun _ _ _ _ h => h.2.1 ▸ .nil)
        fun f' q E heap regs _ state ⟨phase, same, good⟩ _ => ?_
  subst phase same
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  rw [ite_eq_right good]
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 394#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.clock ready) fun q heap regs _ state _ _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoBare (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 402#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.coins ready (by rv_fact)) fun q heap regs _ state q10 _ => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoCall (s := s) (w := T.pool) (g := T.verdict)
    (ret := coreRV64DisconnectTipBase + 418#64) entry
    (as := [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r]) (X := [undoView r])
    (bs := [(r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)]) state
    (by undo_regs) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.opens ready rfl (by region) (by rv_fact) (by rv_fact) (by rv_fact))
      (fun _ _ _ _ h => h.2.1 ▸ .nil) fun f' q E heap regs ⟨q9, _⟩ state ⟨phase, same, _⟩ _ => ?_
  subst phase same
  exact next q heap regs (by rv_fact) state

end BtcLean.Impl.ISA.RV64.Chain
