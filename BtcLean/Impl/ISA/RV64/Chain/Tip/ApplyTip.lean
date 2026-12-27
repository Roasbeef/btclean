import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMerge
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipSettle

/-!
  # The new tip in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyPool`: the program removes the transactions of the block from both pools.
  * `leads_applyTip`: the program calls `SetTip` and `UpdateTip` for the new entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t g : Word} {c k z n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program removes the transactions of the block from the pool of waiting transactions, if
there is one, and from the pool for the transactions of disconnected blocks. -/
theorem leads_applyPool
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ mode code us f W own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (held : f.held = applyHeld e b t) (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q heap j, j ≤ n + 2 * c → ApplyRegs K T cell r e b t q → q 9 = g →
      ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ mode code us f W own j heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1898#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1872#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨waitShown, waiting⟩ := entry.calls.waits node
  have at_ := node.chain.entries e entry.known
  have shown := at_.shown
  have height := at_.height
  rv_run code' 1876
  refine leads_branch (fun none => ?_) fun some => ?_
  · exact next _ mid n (by omega) (by apply_regs) (by rv_fact) state later
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1890#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.clears ready held some (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves _ state _ _ later => ?_
  have q19 : q 19 = b + 80#64 := by rv_fact
  have q9 : q 9 = g := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  clear saves
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1898#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.forgets ready held rfl (by rv_fact) (by rv_fact))
        fun q heap q2 saves _ state _ _ later => ?_
  exact next q heap _ (by omega) (by apply_regs) (by rv_fact) state later

/-- The program calls `SetTip` for the new entry. -/
private theorem tip_settle
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f V own n mid)
    (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g) (u1 : u 1 = ret) (link : ret.toNat % 2 = 0)
    (coins : f.coins = V.active ++ [e]) (enough : n + c ≤ applyRoom c z)
    (u10 : u 10 = K.state + 88#64) (u11 : u 11 = e)
    (next : ∀ q heap W, ApplyRegs K T cell r e b t q → q 9 = g →
      W.active = V.active ++ [e] → Alike K V W →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + c) heap →
        Later p m0 heap → Leads p lib ⟨ret, q, heap⟩ post) :
    Leads p lib ⟨3332688#64, u, mid⟩ post := by
  subst u1
  have chain : NextChain K V f.coins e := ⟨entry.known, .inr ⟨d, entry.last, entry.link, coins⟩⟩
  exact leads_tipSettle entry.calls.toTipCalls state.1 entry.ready.later (apply_stack regs.1) link
    entry.ready.room enough chain u10 u11 fun q heap W q2 saves active alike tip settled =>
      next q heap W (regs.kept (q2.trans regs.1) saves) (by rv_fact) (active.trans coins) alike
        ⟨tip, state.2.settled
          (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩
            (tip.base entry.ready.later).2

set_option maxRecDepth 65536 in
/-- The program calls `SetTip` and `UpdateTip` for the new entry. -/
theorem leads_applyTip
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f V own n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (coins : f.coins = V.active ++ [e]) (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q heap W, ApplyRegs K T cell r e b t q → q 9 = g →
      W.active = V.active ++ [e] → Alike K V W →
      ApplyState p lib H C K T cell r m V R ts i mode code us f W own (n + 2 * c) heap →
        Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1916#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 1898#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine tip_settle (ret := coreRV64ConnectTipBase + 1908#64) (b := b) (t := t) entry state
    (by apply_regs) (g := g) (by rv_fact) (by rv_fact; rfl) (by decide) coins
      (by omega) (by rv_fact) (by rv_fact)
      fun q heap W regs q9 active alike state later => ?_
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 1916#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun W' _ calm ready =>
      have same : W'.active = V.active ++ [e] := calm.1.trans active
      entry.calls.reports (e := e) ready (coins.trans same.symm) (by rw [same]; simp) (by rv_fact)
        (by rv_fact)) fun q heap q2 saves _ state _ _ later => ?_
  rw [show n + c + c = n + 2 * c by omega] at state
  exact next q heap W (by apply_regs) (by rv_fact) active alike state later

end BtcLean.Impl.ISA.RV64.Chain
