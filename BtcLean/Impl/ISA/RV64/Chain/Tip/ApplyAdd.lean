import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyRenew

/-!
  # The connected block in the list of Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_addBlock`: the program adds the block in hand and a new empty record to the list. It
    requests a larger block when the list is full.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b t g E mode code : Word}
  {c k z n cap : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program adds the block in hand and a new empty record to the list. -/
theorem leads_addBlock
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ own) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u9 : u 9 = g)
    (trace : TraceAt p H T.trace a cap xs mid) (real : b ≠ 0#64)
    (place : E = a + BitVec.ofNat 64 (24 * xs.length)) (held : f.held = some ⟨e, b, t, 1⟩)
    (wide : 48 * (xs.length + 1) ≤ largeLimit)
    (enough : n + units (48 * (xs.length + 1)) ≤ applyRoom c z)
    (next : ∀ q heap n', ApplyLast cell r g q → n' ≤ n + units (48 * (xs.length + 1)) →
      ApplyState p lib H C K T cell r m V R ts { i with news := i.news + 1 } mode code us
        { f with held := none } W own n' heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 1096#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 2260#64, u, mid⟩ post := by
  refine leads_pushFill entry state later regs u9 trace real place
    fun q heap regs u15 u18 u23 filled state later => ?_
  have fit : 3 * (xs ++ [(⟨e, b, t, 1⟩ : TipBlock)]).length ≤ 3 * cap := by
    rw [← recordWords_length]
    exact filled.fit
  have size : (xs ++ [(⟨e, b, t, 1⟩ : TipBlock)]).length = xs.length + 1 := by simp
  rw [size] at fit
  by_cases space : xs.length + 2 ≤ cap
  · exact leads_pushRoom entry state later regs filled space place u15 u18 u23 held
      fun q heap regs state => next q heap n regs (by omega) state
  obtain rfl : cap = xs.length + 1 := by omega
  have end_ : E + 24#64 = a + BitVec.ofNat 64 (24 * (xs.length + 1)) := by
    rw [place, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine leads_growNew entry state later regs filled (by omega) wide enough (u15.trans end_) u18 u23
    fun q heap s regs u15 u14 new state later => ?_
  have start : BitVec.ofNat 64 (24 * 0) = 0#64 := rfl
  refine leads_moveCopy (j := xs.length) (l := 0) entry new wide (by omega) regs
    (by rw [u15, start, BitVec.add_zero]) (by rw [u14, start, BitVec.add_zero]) Changes.refl
    (fun _ lt => absurd lt (by omega)) state later fun q mid regs step copy state later => ?_
  refine leads_moveEnd (ys := xs ++ [⟨e, b, t, 1⟩]) entry new wide (by omega) size regs step copy
    state later fun q fin regs trace state => ?_
  exact next q fin _ regs (Nat.le_refl _) (state.give entry held rfl trace)

end BtcLean.Impl.ISA.RV64.Chain
