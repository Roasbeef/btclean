import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFetch

/-!
  # Core's `ConnectTip` on x86-64 checks the block

  Checked claims:
  * `leads_applyCheck`: the program creates a coin view, calls `ConnectBlock`, and tells other parts
    of the program about the verdict. Then it goes on in one of two ways.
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
  {fits : List Word → Word → Prop} {lang fs x y d e b t : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {V : ChainView}
  {R ts : List (Word × Nat)} {post : State → Prop}

/-- The program has one reference to the block in hand. -/
abbrev applyHeld (e b t : Word) : Option TipBlock := some ⟨e, b, t, 1⟩

/-- The coin view in the frame shows the coins after the chain `ys`. -/
abbrev applyLayer (r : Nat → Word) (ys : Option (List Word)) : Option CoinLayer :=
  some ⟨(applyView r).1, ys⟩

/-- What the program knows after `ConnectBlock` if the block fits. -/
abbrev FitNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k z : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (e b t : Word) (n : Nat) (post : State → Prop) : Prop :=
  ∀ q g heap us, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap → q 15 = (applyView r).1 →
    fits V.active e → ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 us
      ⟨V.active, applyLayer r (some (V.active ++ [e])), applyHeld e b t, []⟩ V (applyRest r) n
        heap → Leads p lib ⟨coreAMD64ConnectTipBase + 1792#64, q, g, heap, fs⟩ post

/-- What the program knows after `ConnectBlock` if the block does not fit. -/
abbrev UnfitNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k z : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (e b t : Word) (n : Nat) (post : State → Prop) : Prop :=
  ∀ q g heap us code, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
    q 15 = (applyView r).1 → ¬fits V.active e → code ≠ 5#64 →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 1#64 code us
        ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ V (applyRest r) n heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 520#64, q, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The program creates a coin view. -/
private theorem check_view
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, applyHeld e b t, []⟩ V (applyParts r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + c + c ≤ applyRoom c z)
    (next : ∀ q g heap, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      q 14 = K.state → q 15 = (applyView r).1 →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, applyLayer r (some V.active), applyHeld e b t, []⟩ V (applyRest r)
          (n + c + c) heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 436#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 401#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.coins ready (by x_fact))
    fun q g heap q4 saves forward copy coins state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  have q14 : q 14 = K.state := by x_fact
  clear copy pushed saves chainstate frame
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyCall entry (X := [applyView r]) (rest := applyRest r) state (.refl _)
    (by simp) (by x_fact) (by have := kept.forward; x_fact) back (by unfold Canonical; decide)
    (by omega) (fun _ _ _ ready => entry.calls.opens ready rfl (by region) (by x_fact)
      (by x_fact) (by x_fact)) (fun _ _ _ _ h => h.2.1 ▸ .nil)
    fun f' q g E heap q4 saves forward copy ⟨phase, same, _⟩ state _ => ?_
  subst phase same
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  exact next q g heap q4 kept (by x_fact) (by x_fact) state

/-- `ConnectBlock` returned `good`. Either the block fits, or not. -/
private def Checked (fits : List Word → Word → Prop) (r : Nat → Word) (xs : List Word)
    (e b t good : Word) (f : TipPhase) (mode code : Word) : Prop :=
  good.setWidth 8 ≠ 0#8 ∧ fits xs e ∧ mode = 0#64 ∧ code = 0#64 ∧
      f = ⟨xs, applyLayer r (some (xs ++ [e])), applyHeld e b t, []⟩ ∨
    good.setWidth 8 = 0#8 ∧ ¬fits xs e ∧ mode = 1#64 ∧ code ≠ 5#64 ∧
      f = ⟨xs, applyLayer r none, applyHeld e b t, []⟩

set_option maxRecDepth 65536 in
/-- The program calls `ConnectBlock`. -/
private theorem check_connect
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, applyLayer r (some V.active), applyHeld e b t, []⟩ V (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64) (u14 : u 14 = K.state)
    (u15 : u 15 = (applyView r).1) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q g heap us mode code f, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      q 15 = (applyView r).1 → Checked fits r V.active e b t (q 0) f mode code →
        ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r)
          (n + c) heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 470#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 436#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have block := kept.block
  have entry' := kept.entry
  have verdict := kept.verdict
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550192#64) (v := K.state) (by simp)
    (by region) (by region)
  obtain ⟨again, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709550192#64) K.state := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  have ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := kept
  have kept : ApplyKept K T r e b t u again :=
    ⟨u5, u12, u13, u3, df, by rw [at_t]; x_fact, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact⟩
  clear one two three four
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyJudge entry (X := [])
    (found := fun f q E mode code _ => E = [] ∧ Checked fits r V.active e b t (q 0) f mode code)
    state (.refl _) (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) enough
    (fun V' _ calm ready reason => by
      have done := entry.calls.checks (d := d) (g := bits 0#32) ready reason rfl calm.1.symm
        (by rw [calm.1])
        (calm.1 ▸ entry.last) entry.known entry.link (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact)
      rw [calm.1] at done
      exact done) ?_ ?_
  · rintro f' q F heap ⟨us, rfl, result⟩
    rcases result with ⟨good, fit, phase, reason⟩ | ⟨bad, unfit, phase, code, other, reason⟩
    · exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, .inl ⟨good, fit, rfl, rfl, phase⟩⟩
    · exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl,
        .inr ⟨bad, unfit, rfl, other, phase⟩⟩
  · rintro f' q g E us mode code heap q4 saves forward copy ⟨rfl, result⟩ state _
    replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
      (pushed i lt)
    exact next q g heap us mode code f' q4 kept (by x_fact) result state

set_option maxRecDepth 65536 in
/-- The program calls `BlockChecked`. -/
private theorem check_tell {good mode code : Word} {f : TipPhase} {us : List (Word × Nat)}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r) n
      mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (u15 : u 15 = (applyView r).1) (u0 : u 0 = good) (enough : n + c ≤ applyRoom c z)
    (held : f.held = applyHeld e b t)
    (next : ∀ q g heap us, q 4 = r 4 - 1480#64 → ApplyKept K T r e b t q heap →
      q 15 = (applyView r).1 → (q 14).setWidth 8 = good.setWidth 8 →
        ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ mode code us f V (applyRest r)
          (n + c) heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 511#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 470#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨⟨V', R', _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨hearShown, hear, signalShown, signal⟩ := entry.calls.hears node
  have signals := entry.signals
  have chainstate := kept.state
  have frame := kept.frame
  have block := kept.block
  have verdict := kept.verdict
  x_run code'
  rw [ite_eq_right signals]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyJudge entry (X := [])
    (found := fun f' _ E mode' code' _ => E = [] ∧ f' = f ∧ mode' = mode ∧ code' = code)
    state (.refl _) (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) enough
    (fun _ _ _ ready reason => entry.calls.tells ready reason held signals (by x_fact) (by x_fact)
      (by x_fact)) ?_ ?_
  · rintro f' q F heap ⟨phase, us, rfl, reason⟩
    exact ⟨[], us, _, _, rfl, reason, reason.pairwise, rfl, phase, rfl, rfl⟩
  · rintro f' q g E us mode' code' heap q4 saves forward copy ⟨rfl, rfl, rfl, rfl⟩ state _
    replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
      (pushed i lt)
    have q14 : q 14 = BitVec.setWidth 64 (BitVec.setWidth 32 good) := by x_fact
    exact next q g heap us q4 kept (by x_fact) (by rw [q14]; bv_decide) state

/-- The program checks the block in a new coin view. -/
theorem leads_applyCheck
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, applyHeld e b t, []⟩ V (applyParts r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (enough : n + 4 * c ≤ applyRoom c z)
    (fit : FitNext p lib H C K T fits fs r m k z V R ts e b t (n + 4 * c) post)
    (unfit : UnfitNext p lib H C K T fits fs r m k z V R ts e b t (n + 4 * c) post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 401#64, u, g, mid, fs⟩ post := by
  refine check_view entry state kept u4 (by omega) fun q g heap q4 kept q14 q15 state =>
    check_connect entry state kept q4 q14 q15 (by omega)
      fun q g heap us mode code f q4 kept q15 result state =>
        check_tell entry state kept q4 q15 rfl (by omega) ?_ ?_
  · rcases result with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  intro q' g heap us q4 kept q15 q14 state
  rw [show n + c + c + c + c = n + 4 * c by omega] at state
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  rcases result with ⟨good, yes, rfl, rfl, rfl⟩ | ⟨bad, no, rfl, other, rfl⟩
  · x_run code'
    rw [ite_eq_right (by rw [q14]; exact good)]
    exact fit q' _ heap us q4 kept q15 yes state
  · x_run code'
    rw [ite_eq_left (by rw [q14]; exact bad)]
    exact unfit q' _ heap us code q4 kept q15 no other state

end BtcLean.Impl.ISA.X86.Chain
