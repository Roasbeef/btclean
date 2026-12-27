import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCall

/-!
  # `DisconnectTip` on x86-64 reads the block and creates a coin view

  Checked claims:
  * `leads_undoRead`: the program reads the block of the tip, asks for the time and creates a view
    on top of the set of coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s : Word} {c most : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {g : Flags} {i : Stage} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {post : State → Prop}

/-- The program has one kind of reference to its block: the block of the tip `e`. -/
abbrev undoHeld (e s : Word) (k : Nat) : Option HeldBlock := some ⟨e, s + 16#64, s, k⟩

/-- The coin view in the frame shows the coins after the chain `ys`. -/
abbrev undoLayer (r : Nat → Word) (ys : List Word) : Option CoinLayer :=
  some ⟨(undoView r).1, some ys⟩

set_option maxRecDepth 65536 in
/-- The program reads the block of the tip, and it creates a coin view. -/
theorem leads_undoRead (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts ts ⟨V.active, none, none, []⟩ V
      ((s, 128) :: undoParts r) (units 128) mid)
    (kept :
      UndoKept K r e s T.pool T.verdict u mid) (u4 : u 4 = r 4 - 768#64) (u7 : u 7 = K.manager)
    (u6 : u 6 = s + 16#64) (u2 : u 2 = e)
    (back : readLE mid (r 4 - 768#64) 8 = coreAMD64DisconnectTipBase + 487#64)
    (blank : BlankBlock p s mid) (live : H.block mid s 128)
    (next : ∀ q g heap, q 4 = r 4 - 760#64 → q 13 = (undoView r).1 →
      UndoKept K r e s T.pool T.verdict q heap →
      UndoState p lib H C K T fs r m i V R ts ts
        ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V
          (undoRest r) (units 128 + c + c + c + c) heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 535#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨2229008#64, u, g, mid, fs⟩ post := by
  have total : undoRoom c most = units 168 + 24 * c + most * c := rfl
  have size : units 128 ≤ units 168 := by decide
  have member : e ∈ V.active := by rw [entry.active]; simp
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  refine leads_undoCall entry (as := []) (X := [(s, 128)])
    (bs := undoParts r) state kept (by simp) u4 back (by unfold Canonical; decide) (by omega)
      (fun V' R' calm ready => entry.calls.loads ready rfl live blank entry.tip
        (.inl (calm.1 ▸ member)) u7 u6 u2) (fun _ _ _ _ h => h.2.1 ▸ .nil)
        fun f' q g' E heap q4 kept _ state ⟨phase, same, good⟩ _ => ?_
  subst phase same
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  x_run code'
  rw [ite_eq_right good]
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q g heap q4 kept _ state _ _ => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have one := kept.state
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.coins ready (by x_fact)) fun q g heap q4 kept _ state coins _ => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap state kept back _ => ?_
  refine leads_undoCall entry (as := [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r])
    (X := [undoView r]) (bs := [(r 4 - 656#64, 8), (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)])
    state kept (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.calls.opens ready rfl (by region) (by x_fact) (by x_fact)
        (by x_fact)) (fun _ _ _ _ h => h.2.1 ▸ .nil)
        fun f' q g E heap q4 kept more state ⟨phase, same, _⟩ _ => ?_
  subst phase same
  exact next q g heap q4 (by have := more.1; x_fact) kept state

end BtcLean.Impl.ISA.X86.Chain
