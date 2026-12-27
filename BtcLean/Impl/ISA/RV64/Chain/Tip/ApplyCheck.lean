import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyRead

/-!
  # The check of the block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyCheck`: the program creates a coin view, calls `ConnectBlock`, and tells other parts
    of the program about the verdict. Then it goes on in one of two ways.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List HeldBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)}
  {post : State → Prop}

/-- The program has the block at `b` and one reference to it. The references are counted at `t`. -/
abbrev applyHeld (e b t : Word) : Option HeldBlock := some ⟨e, b, t, 1⟩

/-- The coin view in the frame shows the coins after the chain `ys`. -/
abbrev applyLayer (r : Nat → Word) (ys : Option (List Word)) : Option CoinLayer :=
  some ⟨(applyView r).1, ys⟩

/-- What the program knows after `ConnectBlock` if the block fits. -/
abbrev FitNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m m0 : Memory) (k z : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (e b t : Word) (n : Nat) (post : State → Prop) : Prop :=
  ∀ q heap us, ApplyRegs K T cell r e b t q → q 19 = (applyView r).1 → q 21 = T.verdict →
    fits V.active e → ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ V (applyRest r) n
        heap → Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 1566#64, q, heap⟩ post

/-- What the program knows after `ConnectBlock` if the block does not fit. -/
abbrev UnfitNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m m0 : Memory) (k z : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (e b t : Word) (n : Nat) (post : State → Prop) : Prop :=
  ∀ q heap us code, ApplyRegs K T cell r e b t q → q 21 = T.verdict →
    ¬fits V.active e → code ≠ 5#64 →
      ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 1#64 code us
        ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ V (applyRest r) n heap →
          Later p m0 heap → Leads p lib ⟨coreRV64ConnectTipBase + 410#64, q, heap⟩ post

set_option maxRecDepth 65536 in
/-- The program creates a coin view. -/
private theorem check_view
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, applyHeld e b t, []⟩ V (applyParts r) n mid) (later : Later p m0 mid)
    (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict) (u10 : u 10 = T.logger)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap, ApplyRegs K T cell r e b t q → q 19 = (applyView r).1 →
      q 21 = T.verdict → ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, applyLayer r (some V.active), applyHeld e b t, []⟩ V (applyRest r) (n + 3 * c)
          heap → Later p m0 heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 372#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 258#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 270#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap q2 saves q10 state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 348
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 354#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.coins ready (by rv_fact)) fun q heap q2 saves q10 state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e b t q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall entry (ret := coreRV64ConnectTipBase + 372#64) (X := [applyView r])
    (rest := applyRest r) state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) (by omega)
      (fun _ _ _ ready => entry.calls.opens ready rfl (by region) (by rv_fact) (by rv_fact)
        (by rv_fact)) (fun _ _ _ _ h => h.2.1 ▸ .nil)
          fun f' q E heap q2 saves ⟨phase, same, _⟩ state _ _ later => ?_
  subst phase same
  rw [Nat.add_assoc, Nat.add_assoc, show c + (c + c) = 3 * c by omega] at state
  exact next q heap (by apply_regs) (by rv_fact) (by rv_fact) state later

/-- `ConnectBlock` returned `good`. Either the block fits, or not. -/
private def Checked (fits : List Word → Word → Prop) (r : Nat → Word) (xs : List Word)
    (e b t good : Word) (f : TipPhase) (mode code : Word) : Prop :=
  good ≠ 0#64 ∧ fits xs e ∧ mode = 0#64 ∧ code = 0#64 ∧
      f = ⟨xs, applyLayer r (some (xs ++ [e])), applyHeld e b t, []⟩ ∨
    good = 0#64 ∧ ¬fits xs e ∧ mode = 1#64 ∧ code ≠ 5#64 ∧
      f = ⟨xs, applyLayer r none, applyHeld e b t, []⟩

set_option maxRecDepth 65536 in
/-- The program calls `ConnectBlock`. -/
private theorem check_connect
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, applyLayer r (some V.active), applyHeld e b t, []⟩ V (applyRest r) n mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u19 : u 19 = (applyView r).1)
    (u21 : u 21 = T.verdict) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q heap us mode code f, ApplyRegs K T cell r e b t q → q 19 = (applyView r).1 →
      q 21 = T.verdict → Checked fits r V.active e b t (q 10) f mode code →
        ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r)
          (n + c) heap → Later p m0 heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 388#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 372#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyJudge entry (ret := coreRV64ConnectTipBase + 388#64) (X := [])
    (found := fun f q E mode code _ => E = [] ∧ Checked fits r V.active e b t (q 10) f mode code)
      state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) enough
        (fun V' _ calm ready reason => by
          have done := entry.calls.checks (d := d) ready reason rfl calm.1.symm (by rw [calm.1])
            (calm.1 ▸ entry.last) entry.known entry.link (by rv_fact) (by rv_fact) (by rv_fact)
              (by rv_fact) (by rv_fact) (by rv_fact)
          rw [calm.1] at done
          exact done) ?_ ?_
  · rintro f' q F heap ⟨us, rfl, result⟩
    rcases result with ⟨good, fit, phase, reason⟩ | ⟨bad, unfit, phase, code, other, reason⟩
    · exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, .inl ⟨good, fit, rfl, rfl, phase⟩⟩
    · exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl,
        .inr ⟨bad, unfit, rfl, other, phase⟩⟩
  · rintro f' q E us mode code heap q2 saves ⟨rfl, result⟩ state _ _ later
    exact next q heap us mode code f' (by apply_regs) (by rv_fact) (by rv_fact) result state later

set_option maxRecDepth 65536 in
/-- The program calls `BlockChecked`. -/
private theorem check_tell {good mode code : Word} {f : TipPhase} {us : List (Word × Nat)}
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r) n
      mid)
    (later : Later p m0 mid) (regs : ApplyRegs K T cell r e b t u) (u19 : u 19 = (applyView r).1)
    (u21 : u 21 = T.verdict) (u10 : u 10 = good) (enough : n + c ≤ applyRoom c z)
    (held : f.held = applyHeld e b t)
    (next : ∀ q heap us, ApplyRegs K T cell r e b t q → q 19 = (applyView r).1 →
      q 21 = T.verdict → q 27 = good →
        ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r)
          (n + c) heap → Later p m0 heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 406#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 388#64, u, mid⟩ post := by
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨hearShown, hear⟩ := entry.calls.hears node
  have chainman := node.chain.chainman
  have fields := node.chain.fields
  have signals := entry.signals
  rv_run code'
  rw [ite_eq_right signals]
  rv_run code'
  refine leads_applyJudge entry (ret := coreRV64ConnectTipBase + 406#64) (X := [])
    (found := fun f' _ E mode' code' _ => E = [] ∧ f' = f ∧ mode' = mode ∧ code' = code)
      state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) enough
        (fun _ _ _ ready reason => entry.calls.tells ready reason held signals (by rv_fact)
          (by rv_fact) (by rv_fact)) ?_ ?_
  · rintro f' q F heap ⟨phase, us, rfl, reason⟩
    exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, phase, rfl, rfl⟩
  · rintro f' q E us mode' code' heap q2 saves ⟨rfl, rfl, rfl, rfl⟩ state' _ _ later
    exact next q heap us (by apply_regs) (by rv_fact) (by rv_fact) (by rv_fact) state' later

/-- The program checks the block in a new coin view. -/
theorem leads_applyCheck
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, applyHeld e b t, []⟩ V (applyParts r) n mid) (later : Later p m0 mid)
    (regs : ApplyRegs K T cell r e b t u) (u21 : u 21 = T.verdict) (u10 : u 10 = T.logger)
    (enough : n + 5 * c ≤ applyRoom c z)
    (fit : FitNext p lib H C K T fits cell r m m0 k z V R ts e b t (n + 5 * c) post)
    (unfit : UnfitNext p lib H C K T fits cell r m m0 k z V R ts e b t (n + 5 * c) post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 258#64, u, mid⟩ post := by
  refine check_view entry state later regs u21 u10 (by omega) fun q heap regs q19 q21 state
    later => check_connect entry state later regs q19 q21 (by omega) fun q heap us mode code f regs
      q19 q21 result state later => check_tell entry state later regs q19 q21 rfl (by omega) ?_ ?_
  · rcases result with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  intro q' heap us regs q19 q21 q27 state later
  have code' := (entry.act.frozen later) .connectTip
  rw [show n + 3 * c + c + c = n + 5 * c by omega] at state
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  rcases result with ⟨good, yes, rfl, rfl, rfl⟩ | ⟨bad, no, rfl, other, rfl⟩
  · rv_run code' 410
    rw [ite_eq_right good]
    exact fit q' heap us regs q19 q21 yes state later
  · rv_run code' 410
    exact unfit q' heap us code regs q21 no other state later

end BtcLean.Impl.ISA.RV64.Chain
