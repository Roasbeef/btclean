import BtcLean.Script.Pq.Cost.WeightFrame

/-!
  # A base-layer leaf with a price per signature

  `leafRun` charges 50 units for every non-empty signature, whatever its
  scheme. `pricedRun` is the same interpreter with the 50 replaced by a
  function `charge signature key`. It keeps a ledger of the signature checks
  it ran. The price is taken before the signature is verified, as BIP342
  does, so no verification runs that the budget does not cover.

  `pricedStep` is `leafStep` on a budget shifted by the difference between
  the price and 50. Nothing else in the interpreter is restated, so every
  other rule is the base layer's by construction.

  Checked claims:
  * `pricedRun_flat`: with the price constantly 50 this is `leafRun`.
  * `pricedRun_weight`: an accepted run ends with its starting budget less
    the sum of the prices in its ledger.
  * `pricedRun_ledger_le`: from a non-negative budget, the prices in the
    ledger of an accepted run sum to at most the starting budget.
  * `pricedRun_verified`: every entry of the ledger is a signature that the
    leaf's checker accepted.
  * `pricedRun_mono`: raising prices, or lowering the budget, only removes
    accepted runs and never changes the final stack. Pricing a scheme that
    was free is therefore a soft fork.
-/

namespace BtcLean.Script.Pq.Cost

open BtcLean.Script.Interpreter

/-- A signature check: the signature item and the key item. -/
abbrev Check := List UInt8 × List UInt8

/-- A price in validation weight for checking a signature under a key. -/
abbrev Charge := List UInt8 → List UInt8 → Nat

/-- The total price of a list of checks. -/
def Charge.total (charge : Charge) (checks : List Check) : Nat :=
  (checks.map fun c => charge c.1 c.2).sum

/-- The check a token runs in a state, if it is an executed signature opcode
on a non-empty signature. -/
def checksOf (token : Token) (s : ExecState) : List Check :=
  if s.conditions.all id = true ∧ token.data.length ≤ 520 then
    match Opcode.ofByte token.opcode, s.stack with
    | .checkSig _, key :: sig :: _ => if sig.isEmpty then [] else [(sig, key)]
    | .checkSigAdd, key :: _ :: sig :: _ => if sig.isEmpty then [] else [(sig, key)]
    | _, _ => []
  else []

/-- One step of a base-layer leaf under a price: `leafStep` on a budget
shifted so that its 50 units per check become the price. -/
def pricedStep (charge : Charge) (ctx : Context) (token : Token) (nextByte : Nat)
    (s : ExecState) : Except ScriptError ExecState :=
  leafStep ctx token nextByte
    (withWeight (s.validationWeight + 50 * (checksOf token s).length
      - charge.total (checksOf token s)) s)

/-- Run the remaining bytes of a leaf under a price, adding each check that
ran to the ledger. -/
def pricedRun (charge : Charge) (ctx : Context) (rest : List UInt8) (s : ExecState)
    (ledger : List Check) : Except ScriptError (ExecState × List Check) :=
  match rest with
  | [] => if s.conditions.isEmpty then .ok (s, ledger) else .error .unbalancedConditional
  | op :: tail =>
    match _h : Token.read op tail with
    | none => .error .badOpcode
    | some (token, after) =>
      match pricedStep charge ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => pricedRun charge ctx after next (checksOf token s ++ ledger)
termination_by rest.length
decreasing_by exact Token.read_progress _h

private theorem withWeight_self (s : ExecState) : withWeight s.validationWeight s = s := rfl

private theorem checkStackSize_weight {r : Except ScriptError ExecState} {s' : ExecState}
    (h : r >>= checkStackSize = .ok s') :
    ∃ x, r = .ok x ∧ s'.validationWeight = x.validationWeight ∧
      ∀ v, checkStackSize (withWeight v x) = .ok (withWeight v s') := by
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, hs⟩ := h
  refine ⟨x, hx, ?_⟩
  unfold checkStackSize at hs ⊢
  split at hs
  · cases hs
  · cases hs
    rename_i hle
    refine ⟨rfl, fun v => ?_⟩
    simp only [withWeight, hle, ite_false]

/-- The outcome of a check that succeeds, and of the same check on another
budget: a non-empty signature spends 50 units and was accepted by the
checker, and an empty one spends nothing. -/
private theorem checkKeyed_ok {ctx : Context} {s s' : ExecState} {sig key : List UInt8} {b : Bool}
    (h : checkKeyedSignature ctx s sig key = .ok (b, s')) :
    (sig.isEmpty = true ∧ s' = s ∧
      ∀ v, checkKeyedSignature ctx (withWeight v s) sig key = .ok (b, withWeight v s)) ∨
    (sig.isEmpty = false ∧ s' = withWeight (s.validationWeight - 50) s ∧
      0 ≤ s.validationWeight - 50 ∧
      (∃ pos, ctx.checker.checkSchnorr sig key pos = .ok ()) ∧
      ∀ v, 50 ≤ v →
        checkKeyedSignature ctx (withWeight v s) sig key = .ok (b, withWeight (v - 50) s)) := by
  cases hs : sig.isEmpty with
  | true =>
    left
    simp only [checkKeyedSignature, hs, Bool.not_true, Bool.false_and] at h ⊢
    cases hk : key.isEmpty with
    | true => simp [hk] at h
    | false =>
      simp only [hk, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, rfl, fun v => by simp [withWeight]⟩
  | false =>
    right
    simp only [checkKeyedSignature, hs, Bool.not_false, Bool.true_and, ite_true,
      decide_eq_true_eq] at h ⊢
    by_cases hw : s.validationWeight - 50 < 0
    · simp [hw] at h
    · simp only [hw, ite_false] at h
      cases hk : key.isEmpty with
      | true => simp [hk] at h
      | false =>
        simp only [hk] at h
        cases hc : ctx.checker.checkSchnorr sig key (codeSeparatorPosition s) with
        | error e =>
          have : codeSeparatorPosition { s with validationWeight := s.validationWeight - 50 } =
            codeSeparatorPosition s := rfl
          simp [this, hc] at h
        | ok u =>
          have hp : ∀ w, codeSeparatorPosition { s with validationWeight := w } =
            codeSeparatorPosition s := fun _ => rfl
          simp only [hp, hc, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨trivial, rfl, by omega, ⟨_, hc⟩, fun v hv => ?_⟩
          have : ¬ v - 50 < 0 := by omega
          simp only [withWeight, this, ite_false, Bool.false_eq_true]
          rw [show codeSeparatorPosition
            { s with validationWeight := v - 50 } = codeSeparatorPosition s from rfl, hc]

set_option linter.flexible false in
/-- A successful base-layer step: it spends 50 units for each check it runs
and stays non-negative if it ran one, the checker accepted each check, and
the step gives the same result from any budget that covers it. -/
theorem leafStep_ok {ctx : Context} (hts : ctx.sigVersion = .tapscript) {t : Token} {n : Nat}
    {s s' : ExecState} (h : leafStep ctx t n s = .ok s') :
    s'.validationWeight = s.validationWeight - 50 * (checksOf t s).length ∧
    (checksOf t s ≠ [] → 0 ≤ s'.validationWeight) ∧
    (∀ c ∈ checksOf t s, ∃ pos, ctx.checker.checkSchnorr c.1 c.2 pos = .ok ()) ∧
    ∀ v, (checksOf t s ≠ [] → 50 ≤ v) →
      leafStep ctx t n (withWeight v s) =
        .ok (withWeight (v - 50 * (checksOf t s).length) s') := by
  have hframe : (s.conditions.all id = true → isSigOp (Opcode.ofByte t.opcode) = false) →
      step ctx t n s = .ok s' → s'.validationWeight = s.validationWeight ∧
        ∀ v, step ctx t n (withWeight v s) = .ok (withWeight v s') := by
    intro hop hs
    have hv : ∀ v, step ctx t n (withWeight v s) = .ok (withWeight v s') := fun v => by
      rw [step_withWeight v hop, hs]; rfl
    refine ⟨?_, hv⟩
    have := hv s.validationWeight
    rw [withWeight_self, hs] at this
    have hw := congrArg ExecState.validationWeight (Except.ok.inj this)
    exact hw
  by_cases hx : s.conditions.all id = true ∧ t.data.length ≤ 520
  case neg =>
    have hnil : checksOf t s = [] := by simp only [checksOf, hx, ite_false]
    have hstep : ∀ v, leafStep ctx t n (withWeight v s) = step ctx t n (withWeight v s) := by
      intro v; simp only [leafStep, withWeight, hx, ite_false]
    have h₀ : step ctx t n s = .ok s' := by
      have := hstep s.validationWeight
      rw [withWeight_self] at this
      rw [← this]; exact h
    have hop : s.conditions.all id = true → isSigOp (Opcode.ofByte t.opcode) = false := by
      intro hc
      have hlen : 520 < t.data.length := by
        by_contra hl; exact hx ⟨hc, by omega⟩
      simp [step, dispatch, hlen, bind, Except.bind] at h₀
    obtain ⟨h₁, h₂⟩ := hframe hop h₀
    simp only [hnil, List.length_nil, ne_eq, not_true_eq_false, false_implies, List.not_mem_nil,
      implies_true, true_and]
    refine ⟨by simp [h₁], fun v _ => ?_⟩
    rw [hstep, h₂]; simp
  case pos =>
    have hsame : ∀ v, (withWeight v s).conditions = s.conditions := fun _ => rfl
    cases hop : Opcode.ofByte t.opcode
    case checkSig verify =>
      simp only [leafStep, hx, and_self, ite_true, hop] at h
      have hgoal : ∀ v, leafStep ctx t n (withWeight v s) =
          checkSigOp ctx verify (withWeight v s) >>= checkStackSize := by
        intro v; simp only [leafStep, hsame, hx, and_self, ite_true, hop]
      obtain ⟨x, hx₁, hw, hcs⟩ := checkStackSize_weight h
      unfold checkSigOp at hx₁
      rcases hst : s.stack with _ | ⟨key, _ | ⟨sig, r⟩⟩
      · simp [hst] at hx₁
      · simp [hst] at hx₁
      · simp only [hst] at hx₁
        cases hc : checkKeyedSignature ctx s sig key with
        | error e => simp [hc] at hx₁
        | ok p =>
          obtain ⟨b, s₁⟩ := p
          simp only [hc] at hx₁
          have hrun : ∀ v w, checkKeyedSignature ctx (withWeight v s) sig key =
              .ok (b, withWeight w s) → (∀ u, s₁ = withWeight u s ∨ True) →
              checkSigOp ctx verify (withWeight v s) = .ok (withWeight w x) := by
            intro v w hv _
            have hst' : (withWeight v s).stack = key :: sig :: r := hst
            simp only [checkSigOp, hst', hv]
            rcases checkKeyed_ok hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
            · cases verify <;> cases b <;> simp at hx₁ ⊢ <;> subst hx₁ <;> rfl
          have hxw : x.validationWeight = s₁.validationWeight := by
            cases verify <;> cases b <;> simp at hx₁ <;> subst hx₁ <;> rfl
          rcases checkKeyed_ok hc with ⟨he, rfl, hv⟩ | ⟨he, rfl, hnn, hok, hv⟩
          · have hnil : checksOf t s₁ = [] := by simp [checksOf, hx, hop, hst, he]
            refine ⟨by simp [hnil, hw, hxw], by simp [hnil], by simp [hnil], fun v _ => ?_⟩
            rw [hgoal, hrun v v (hv v) (fun _ => .inr trivial)]
            simp [hnil, bind, Except.bind, hcs]
          · have hone : checksOf t s = [(sig, key)] := by simp [checksOf, hx, hop, hst, he]
            refine ⟨by simp [hone, hw, hxw, withWeight], fun _ => by rw [hw, hxw]; exact hnn,
              by simpa [hone] using hok, fun v h50 => ?_⟩
            have h50 := h50 (by simp [hone])
            rw [hgoal, hrun v (v - 50) (hv v h50) (fun _ => .inr trivial)]
            simp [hone, bind, Except.bind, hcs]
    case checkSigAdd =>
      simp only [leafStep, hx, and_self, ite_true, hop] at h
      have hgoal : ∀ v, leafStep ctx t n (withWeight v s) =
          checkSigAddOp ctx (withWeight v s) >>= checkStackSize := by
        intro v; simp only [leafStep, hsame, hx, and_self, ite_true, hop]
      obtain ⟨x, hx₁, hw, hcs⟩ := checkStackSize_weight h
      unfold checkSigAddOp at hx₁
      rcases hst : s.stack with _ | ⟨key, _ | ⟨num, _ | ⟨sig, r⟩⟩⟩
      · simp [hst] at hx₁
      · simp [hst] at hx₁
      · simp [hst] at hx₁
      · simp only [hst] at hx₁
        cases hnum : readNumber num with
        | error e => simp [hnum] at hx₁
        | ok m =>
          simp only [hnum] at hx₁
          cases hc : checkKeyedSignature ctx s sig key with
          | error e => simp [hc] at hx₁
          | ok p =>
            obtain ⟨b, s₁⟩ := p
            simp only [hc, Except.ok.injEq] at hx₁
            subst hx₁
            have hrun : ∀ v w, checkKeyedSignature ctx (withWeight v s) sig key =
                .ok (b, withWeight w s) →
                checkSigAddOp ctx (withWeight v s) = .ok (withWeight w
                  { s₁ with stack := ScriptNum.encode (m + if b then 1 else 0) :: r }) := by
              intro v w hv
              have hst' : (withWeight v s).stack = key :: num :: sig :: r := hst
              simp only [checkSigAddOp, hst', hnum, hv]
              rcases checkKeyed_ok hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
            rcases checkKeyed_ok hc with ⟨he, rfl, hv⟩ | ⟨he, rfl, hnn, hok, hv⟩
            · have hnil : checksOf t s₁ = [] := by simp [checksOf, hx, hop, hst, he]
              refine ⟨by simp [hnil, hw], by simp [hnil], by simp [hnil], fun v _ => ?_⟩
              rw [hgoal, hrun v v (hv v)]
              simp [hnil, bind, Except.bind, hcs]
            · have hone : checksOf t s = [(sig, key)] := by simp [checksOf, hx, hop, hst, he]
              refine ⟨by simp [hone, hw, withWeight], fun _ => by rw [hw]; exact hnn,
                by simpa [hone] using hok, fun v h50 => ?_⟩
              have h50 := h50 (by simp [hone])
              rw [hgoal, hrun v (v - 50) (hv v h50)]
              simp [hone, bind, Except.bind, hcs]
    case checkMultiSig verify =>
      have h₀ : step ctx t n s = .ok s' := by
        simpa only [leafStep, hx, and_self, ite_true, hop] using h
      have hlen : ¬ 520 < t.data.length := by omega
      simp [step, dispatch, hlen, hop, hx.1, execute, checkMultiSig, countOpcode, hts,
        Opcode.isDisabled, SigVersion.isPreTapscript, bind, Except.bind] at h₀
    all_goals
      have hnil : checksOf t s = [] := by simp only [checksOf, hx, and_self, ite_true, hop]
      have hstep : ∀ v, leafStep ctx t n (withWeight v s) = step ctx t n (withWeight v s) := by
        intro v; simp only [leafStep, hsame, hx, and_self, ite_true, hop]
      have h₀ : step ctx t n s = .ok s' := by
        have := hstep s.validationWeight
        rw [withWeight_self] at this
        rw [← this]; exact h
      obtain ⟨h₁, h₂⟩ := hframe (fun _ => by rw [hop]; rfl) h₀
      simp only [hnil, List.length_nil, ne_eq, not_true_eq_false, false_implies, List.not_mem_nil,
        implies_true, true_and]
      refine ⟨by simp [h₁], fun v _ => ?_⟩
      rw [hstep, h₂]; simp

/-- With the price constantly 50, a priced step is the base-layer step. -/
theorem pricedStep_flat (ctx : Context) (t : Token) (n : Nat) (s : ExecState) :
    pricedStep (fun _ _ => 50) ctx t n s = leafStep ctx t n s := by
  have h : Charge.total (fun _ _ => 50) (checksOf t s) = 50 * (checksOf t s).length := by
    simp [Charge.total, Nat.mul_comm]
  have hw : s.validationWeight + 50 * (checksOf t s).length
      - (Charge.total (fun _ _ => 50) (checksOf t s) : Nat) = s.validationWeight := by
    rw [h]; push_cast; omega
  rw [pricedStep, hw, withWeight_self]

private theorem checksOf_withWeight (t : Token) (v : Int) (s : ExecState) :
    checksOf t (withWeight v s) = checksOf t s := rfl

private theorem checksOf_length_le (t : Token) (s : ExecState) : (checksOf t s).length ≤ 1 := by
  unfold checksOf
  repeat' split
  all_goals simp

/-- A successful priced step spends exactly the price of the check it ran,
does not overdraw the budget for it, and ran only checks the checker
accepted. -/
theorem pricedStep_ok {charge : Charge} {ctx : Context} (hts : ctx.sigVersion = .tapscript)
    {t : Token} {n : Nat} {s s' : ExecState} (h : pricedStep charge ctx t n s = .ok s') :
    s'.validationWeight = s.validationWeight - charge.total (checksOf t s) ∧
    (checksOf t s ≠ [] → 0 ≤ s'.validationWeight) ∧
    ∀ c ∈ checksOf t s, ∃ pos, ctx.checker.checkSchnorr c.1 c.2 pos = .ok () := by
  obtain ⟨h₁, h₂, h₃, -⟩ := leafStep_ok hts h
  simp only [checksOf_withWeight] at h₁ h₂ h₃
  refine ⟨?_, h₂, h₃⟩
  rw [h₁]; simp only [withWeight]; omega

/-- A priced step accepted under higher prices and a lower budget is
accepted under lower prices and a higher budget, with the same state apart
from the budget, which stays at least as high. -/
theorem pricedStep_mono {low high : Charge} (hle : ∀ sig key, low sig key ≤ high sig key)
    {ctx : Context} (hts : ctx.sigVersion = .tapscript) {t : Token} {n : Nat}
    {s s' : ExecState} (h : pricedStep high ctx t n s = .ok s') {v : Int}
    (hv : s.validationWeight ≤ v) :
    ∃ v', s'.validationWeight ≤ v' ∧
      pricedStep low ctx t n (withWeight v s) = .ok (withWeight v' s') := by
  obtain ⟨hw, hnn, -⟩ := pricedStep_ok hts h
  obtain ⟨-, -, -, hany⟩ := leafStep_ok hts h
  simp only [checksOf_withWeight] at hany
  have htot : low.total (checksOf t s) ≤ high.total (checksOf t s) :=
    List.sum_le_sum fun c _ => hle c.1 c.2
  have hlen := checksOf_length_le t s
  refine ⟨v - low.total (checksOf t s), by omega, ?_⟩
  have hgo := hany (v + 50 * (checksOf t s).length - low.total (checksOf t s)) (by
    intro hne
    have := hnn hne
    have : 1 ≤ (checksOf t s).length := List.length_pos_iff.mpr hne
    omega)
  unfold pricedStep
  simp only [checksOf_withWeight]
  refine Eq.trans hgo ?_
  congr 2
  omega

theorem pricedRun_nil (charge : Charge) (ctx : Context) (s : ExecState) (ledger : List Check) :
    pricedRun charge ctx [] s ledger =
      if s.conditions.isEmpty then .ok (s, ledger) else .error .unbalancedConditional := by
  rw [pricedRun]

theorem pricedRun_cons {charge : Charge} {ctx : Context} {op : UInt8} {tail after : List UInt8}
    {token : Token} (s : ExecState) (ledger : List Check)
    (h : Token.read op tail = some (token, after)) :
    pricedRun charge ctx (op :: tail) s ledger =
      match pricedStep charge ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => pricedRun charge ctx after next (checksOf token s ++ ledger) := by
  rw [pricedRun]
  split
  · simp_all
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl

theorem pricedRun_cons_none {charge : Charge} {ctx : Context} {op : UInt8} {tail : List UInt8}
    (s : ExecState) (ledger : List Check) (h : Token.read op tail = none) :
    pricedRun charge ctx (op :: tail) s ledger = .error .badOpcode := by
  rw [pricedRun]
  split
  · rfl
  · simp_all

/-- With the price constantly 50 the priced run is the base-layer run. -/
theorem pricedRun_flat (ctx : Context) (rest : List UInt8) (s : ExecState)
    (ledger : List Check) :
    (pricedRun (fun _ _ => 50) ctx rest s ledger).map Prod.fst = leafRun ctx rest s := by
  induction hn : rest.length using Nat.strong_induction_on generalizing rest s ledger with
  | _ n ih =>
    match rest with
    | [] => rw [pricedRun_nil, leafRun_nil]; split <;> rfl
    | op :: tail =>
      cases hr : Token.read op tail with
      | none =>
        rw [pricedRun_cons_none s ledger hr, leafRun]
        split
        · rfl
        · simp_all
      | some p =>
        obtain ⟨token, after⟩ := p
        rw [pricedRun_cons s ledger hr, leafRun_cons_of_read s hr, pricedStep_flat]
        cases leafStep ctx token (ctx.script.length - after.length) s with
        | error e => rfl
        | ok next => exact ih _ (hn ▸ Token.read_progress hr) after next _ rfl

/-- The facts an accepted priced run carries: the ledger grew by the checks
that ran, the budget fell by their total price, it was not overdrawn, and
the checker accepted each of them. -/
theorem pricedRun_ok {charge : Charge} {ctx : Context} (hts : ctx.sigVersion = .tapscript)
    {rest : List UInt8} {s s' : ExecState} {ledger ledger' : List Check}
    (h : pricedRun charge ctx rest s ledger = .ok (s', ledger')) :
    ∃ ran, ledger' = ran ++ ledger ∧
      s'.validationWeight = s.validationWeight - charge.total ran ∧
      (0 ≤ s.validationWeight → 0 ≤ s'.validationWeight) ∧
      ∀ c ∈ ran, ∃ pos, ctx.checker.checkSchnorr c.1 c.2 pos = .ok () := by
  induction hn : rest.length using Nat.strong_induction_on generalizing rest s ledger with
  | _ n ih =>
    match rest with
    | [] =>
      rw [pricedRun_nil] at h
      split at h
      · cases h; exact ⟨[], by simp [Charge.total]⟩
      · cases h
    | op :: tail =>
      cases hr : Token.read op tail with
      | none => rw [pricedRun_cons_none s ledger hr] at h; cases h
      | some p =>
        obtain ⟨token, after⟩ := p
        rw [pricedRun_cons s ledger hr] at h
        cases hs : pricedStep charge ctx token (ctx.script.length - after.length) s with
        | error e => rw [hs] at h; cases h
        | ok next =>
          rw [hs] at h
          obtain ⟨hw, hnn, hok⟩ := pricedStep_ok hts hs
          obtain ⟨ran, hl, hw', hnn', hok'⟩ := ih _ (hn ▸ Token.read_progress hr) h rfl
          have htot : charge.total (ran ++ checksOf token s) =
              charge.total ran + charge.total (checksOf token s) := by simp [Charge.total]
          refine ⟨ran ++ checksOf token s, by simp [hl], by rw [htot, hw', hw]; push_cast; omega,
            fun h0 => hnn' ?_, ?_⟩
          · by_cases he : checksOf token s = []
            · rw [hw, he]; simpa [Charge.total] using h0
            · exact hnn he
          · intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact hok' c hc
            · exact hok c hc

/-- An accepted run ends with its starting budget less the prices in its
ledger. -/
theorem pricedRun_weight {charge : Charge} {ctx : Context} (hts : ctx.sigVersion = .tapscript)
    {rest : List UInt8} {s s' : ExecState} {ledger : List Check}
    (h : pricedRun charge ctx rest s [] = .ok (s', ledger)) :
    s'.validationWeight = s.validationWeight - charge.total ledger := by
  obtain ⟨ran, hl, hw, -⟩ := pricedRun_ok hts h
  simpa [hl] using hw

/-- The prices of the checks an accepted run executed sum to at most its
starting budget. -/
theorem pricedRun_ledger_le {charge : Charge} {ctx : Context}
    (hts : ctx.sigVersion = .tapscript) {rest : List UInt8} {s s' : ExecState}
    {ledger : List Check} (h0 : 0 ≤ s.validationWeight)
    (h : pricedRun charge ctx rest s [] = .ok (s', ledger)) :
    (charge.total ledger : Int) ≤ s.validationWeight := by
  obtain ⟨ran, hl, hw, hnn, -⟩ := pricedRun_ok hts h
  have := hnn h0
  simp only [List.append_nil] at hl
  subst hl; omega

/-- Every check in the ledger of an accepted run was accepted by the leaf's
checker. -/
theorem pricedRun_verified {charge : Charge} {ctx : Context}
    (hts : ctx.sigVersion = .tapscript) {rest : List UInt8} {s s' : ExecState}
    {ledger : List Check} (h : pricedRun charge ctx rest s [] = .ok (s', ledger)) :
    ∀ c ∈ ledger, ∃ pos, ctx.checker.checkSchnorr c.1 c.2 pos = .ok () := by
  obtain ⟨ran, hl, -, -, hok⟩ := pricedRun_ok hts h
  simpa [hl] using hok

/-- Raising prices or lowering the budget only removes accepted runs: what
is accepted under the higher prices is accepted under the lower ones, with
the same ledger and the same final state apart from the budget left. -/
theorem pricedRun_mono {low high : Charge} (hle : ∀ sig key, low sig key ≤ high sig key)
    {ctx : Context} (hts : ctx.sigVersion = .tapscript) {rest : List UInt8} {s s' : ExecState}
    {ledger ledger' : List Check}
    (h : pricedRun high ctx rest s ledger = .ok (s', ledger')) {v : Int}
    (hv : s.validationWeight ≤ v) :
    ∃ v', s'.validationWeight ≤ v' ∧
      pricedRun low ctx rest (withWeight v s) ledger = .ok (withWeight v' s', ledger') := by
  induction hn : rest.length using Nat.strong_induction_on generalizing rest s ledger v with
  | _ n ih =>
    match rest with
    | [] =>
      rw [pricedRun_nil] at h
      split at h
      · rename_i hc
        cases h
        refine ⟨v, hv, ?_⟩
        rw [pricedRun_nil]
        simp only [withWeight, hc, ite_true]
      · cases h
    | op :: tail =>
      cases hr : Token.read op tail with
      | none => rw [pricedRun_cons_none s ledger hr] at h; cases h
      | some p =>
        obtain ⟨token, after⟩ := p
        rw [pricedRun_cons s ledger hr] at h
        cases hs : pricedStep high ctx token (ctx.script.length - after.length) s with
        | error e => rw [hs] at h; cases h
        | ok next =>
          rw [hs] at h
          obtain ⟨w, hw, hstep⟩ := pricedStep_mono hle hts hs hv
          obtain ⟨v', hv', hrun⟩ := ih _ (hn ▸ Token.read_progress hr) h hw rfl
          refine ⟨v', hv', ?_⟩
          rw [pricedRun_cons _ ledger hr, hstep]
          exact hrun

end BtcLean.Script.Pq.Cost
