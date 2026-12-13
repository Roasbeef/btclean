import LeanScript.Pq.HashFrag
import LeanScript.Pq.Tail

/-!
  # Base-layer leaves and their correctness

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  A `Leaf` is a base-layer leaf: its kind (ECC or PQC), its verify
  fragments in order, and its final fragment. Its script is the encoding of
  the fragments' tokens. `Leaf.Eval` is its meaning on a witness stack (top
  first): the stack splits into the items of each verify fragment, in
  script order from the top, then the items of the final fragment; every
  verify fragment accepts its items; and the final fragment leaves a true
  element.

  The correctness theorem relates the meaning to the base-layer leaf
  execution `Script.Pq.executeLeaf`, for any signature checker:

  * `Leaf.eval_of_executeLeaf`: an accepted stack satisfies the meaning,
    with CLTV and CSV active. No resource side condition.
  * `Leaf.executeLeaf_of_eval`: a stack that satisfies the meaning is
    accepted, given that accepted signature items are at least 50 bytes
    (`SigWeight`), room on the stack for the leaf's peak, and validation
    weight at least the stack's byte length.
  * `Leaf.executeLeaf_iff`: the two together.
  * `Leaf.satisfy_sound`: what the satisfier returns satisfies the
    meaning.
  * `Leaf.eval_nil`, `Leaf.eval_cons` and the lemmas after them read a
    leaf's meaning one fragment at a time.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- A base-layer leaf: verify fragments followed by a final fragment, under
a leaf kind. -/
structure Leaf where
  /-- The kind of the leaf, which fixes its leaf version and the key types
  its signature checks accept. -/
  kind : LeafKind
  /-- The verify fragments, in script order. -/
  body : List Frag
  /-- The final fragment, which leaves the script's result. -/
  last : Tail

/-- The tokens of a list of verify fragments. -/
def bodyTokens (fs : List Frag) : List Token := fs.flatMap (·.tokens)

/-- The largest peak among verify fragments. -/
def bodyPeak : List Frag → Nat
  | [] => 0
  | f :: fs => max f.peak (bodyPeak fs)

/-- The meaning of verify fragments on witness items (top first): the items
split into each fragment's items, in order, and each fragment accepts
its own. -/
def bodyEval (env : Env) : List Frag → List (List UInt8) → Prop
  | [], w => w = []
  | f :: fs, w => ∃ wf wr, w = wf ++ wr ∧ f.eval env wf ∧ bodyEval env fs wr

/-- Witness items for verify fragments from material, if every fragment can
be satisfied. -/
def bodySatisfy (env : Env) (m : Material) : List Frag → Option (List (List UInt8))
  | [] => some []
  | f :: fs => (f.satisfy env m).bind fun wf => (bodySatisfy env m fs).map fun wr => wf ++ wr

/-- What the satisfier returns for verify fragments is accepted by them. -/
theorem bodySatisfy_sound {env : Env} {m : Material} :
    ∀ {fs : List Frag} {w : List (List UInt8)}, bodySatisfy env m fs = some w →
      bodyEval env fs w
  | [], w, h => by
    simp only [bodySatisfy, Option.some.injEq] at h
    exact h.symm
  | f :: fs, w, h => by
    cases hf : f.satisfy env m with
    | none => simp [bodySatisfy, hf] at h
    | some wf =>
      cases hr : bodySatisfy env m fs with
      | none => simp [bodySatisfy, hf, hr] at h
      | some wr =>
        simp only [bodySatisfy, hf, hr, Option.bind_some, Option.map_some,
          Option.some.injEq] at h
        exact ⟨wf, wr, h.symm, f.satisfy_sound hf, bodySatisfy_sound hr⟩

/-- Completeness of the run of verify fragments: from a ready state whose
stack is accepted items above `rest`, the tokens run and leave `rest`. -/
theorem body_run_complete {ctx : Context} (hctx : TapContext ctx)
    (henv : SigWeight (Env.tapscript ctx.checker)) :
    ∀ {fs : List Frag} {s : ExecState} {w rest : List (List UInt8)},
      bodyEval (Env.tapscript ctx.checker) fs w → Ready s → s.stack = w ++ rest →
      s.stack.length + s.altStack.length + bodyPeak fs ≤ 1000 →
      (weightOf w : Int) ≤ s.validationWeight →
      ∃ s', leafRunTokens ctx (bodyTokens fs) s = .ok s' ∧ Frame s s' ∧ s'.stack = rest ∧
        s.validationWeight ≤ s'.validationWeight + weightOf w
  | [], s, w, rest, hev, _, hstack, _, _ => by
    obtain rfl : w = [] := hev
    exact ⟨s, rfl, Frame.refl s, by simpa using hstack, by simp [weightOf]⟩
  | f :: fs, s, w, rest, hev, hs, hstack, hroom, hw => by
    obtain ⟨wf, wr, rfl, hf, hr⟩ := hev
    simp only [bodyPeak] at hroom
    rw [weightOf_append] at hw
    rw [List.append_assoc] at hstack
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := f.run_complete hctx henv hf hs hstack (by omega)
      (by push_cast at hw ⊢; omega)
    have hlen := congrArg List.length hstack
    simp only [List.length_append] at hlen
    obtain ⟨s₂, h₂, f₂, st₂, w₂⟩ := body_run_complete hctx henv hr (hs.of_frame f₁) st₁
      (by rw [st₁, f₁.1, List.length_append]; omega) (by push_cast at hw ⊢; omega)
    refine ⟨s₂, ?_, f₁.trans f₂, st₂, by rw [weightOf_append]; push_cast; omega⟩
    simp only [bodyTokens, List.flatMap_cons]
    exact leafRunTokens_append_eq_ok.mpr ⟨s₁, h₁, h₂⟩

/-- Soundness of the run of verify fragments: every successful run from a
ready state consumed accepted items and left the rest. -/
theorem body_run_sound {ctx : Context} (hctx : TapContext ctx) :
    ∀ {fs : List Frag} {s s' : ExecState}, Ready s →
      s.stack.length + s.altStack.length ≤ 1000 →
      leafRunTokens ctx (bodyTokens fs) s = .ok s' →
      ∃ w rest, s.stack = w ++ rest ∧ bodyEval (Env.tapscript ctx.checker) fs w ∧
        s'.stack = rest ∧ Frame s s'
  | [], s, s', _, _, h => by
    cases h
    exact ⟨[], s.stack, rfl, rfl, rfl, Frame.refl s⟩
  | f :: fs, s, s', hs, hroom, h => by
    simp only [bodyTokens, List.flatMap_cons] at h
    obtain ⟨s₁, h₁, h₂⟩ := leafRunTokens_append_eq_ok.mp h
    obtain ⟨wf, r₁, st, hf, st₁, f₁⟩ := f.run_sound hctx hs hroom h₁
    have hlen := congrArg List.length st
    simp only [List.length_append] at hlen
    obtain ⟨wr, rest, st', hr, st₂, f₂⟩ := body_run_sound hctx (hs.of_frame f₁)
      (by rw [st₁, f₁.1]; omega) h₂
    exact ⟨wf ++ wr, rest, by rw [st, ← st₁, st', List.append_assoc], ⟨wf, wr, rfl, hf, hr⟩,
      st₂, f₁.trans f₂⟩

namespace Leaf

/-- The tokens of a leaf: its verify fragments, then its final fragment. -/
def tokens (l : Leaf) : List Token := bodyTokens l.body ++ l.last.tokens

/-- The leaf script. -/
def script (l : Leaf) : List UInt8 := encodeTokens l.tokens

/-- Stack elements the leaf needs above its witness items while it runs. -/
def peak (l : Leaf) : Nat := max (bodyPeak l.body) l.last.peak

/-- The meaning of a leaf on a witness stack (top first): the items of the
verify fragments, each accepted, then the items of the final fragment,
which leaves a true element. -/
def Eval (l : Leaf) (env : Env) (w : List (List UInt8)) : Prop :=
  ∃ wb wl top, w = wb ++ wl ∧ bodyEval env l.body wb ∧ l.last.eval env wl top ∧
    castToBool top = true

/-- A witness stack for the leaf from material, if every fragment can be
satisfied. -/
def satisfy (l : Leaf) (env : Env) (m : Material) : Option (List (List UInt8)) :=
  (bodySatisfy env m l.body).bind fun wb => (l.last.satisfy env m).map fun wl => wb ++ wl

/-- What the satisfier returns satisfies the leaf's meaning. -/
theorem satisfy_sound {l : Leaf} {env : Env} {m : Material} {w : List (List UInt8)}
    (h : l.satisfy env m = some w) : l.Eval env w := by
  cases hb : bodySatisfy env m l.body with
  | none => simp [satisfy, hb] at h
  | some wb =>
    cases hl : l.last.satisfy env m with
    | none => simp [satisfy, hb, hl] at h
    | some wl =>
      simp only [satisfy, hb, hl, Option.bind_some, Option.map_some, Option.some.injEq] at h
      obtain ⟨top, hev, htop⟩ := l.last.satisfy_sound hl
      exact ⟨wb, wl, top, h.symm, bodySatisfy_sound hb, hev, htop⟩

/-- Every token of a leaf is direct and neither `OP_SUCCESSx` nor
`OP_CODESEPARATOR`. -/
theorem tokens_direct (l : Leaf) : ∀ t ∈ l.tokens,
    tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab := by
  intro t ht
  simp only [tokens, bodyTokens, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ⟨f, -, hf⟩ | ht
  · exact f.direct t hf
  · exact l.last.direct t ht

/-- The script of a leaf has no `OP_SUCCESSx` opcode and tokenizes to its
end. -/
theorem scan_script (l : Leaf) : OpSuccessScan.scan l.script = .exhausted :=
  scan_encodeTokens fun t ht => ⟨(l.tokens_direct t ht).1, (l.tokens_direct t ht).2.1⟩

private theorem leafEval_script (l : Leaf) (flags : Flags) (checker : SignatureChecker)
    (weight : Int) (w : List (List UInt8)) :
    leafEval flags checker weight l.script w =
      (match leafRunTokens ⟨flags, .tapscript, checker, l.script⟩ l.tokens
          (ExecState.initial w weight) with
        | .ok s' => leafRun ⟨flags, .tapscript, checker, l.script⟩ [] s'
        | .error e => .error e).map (fun s : ExecState => s.stack) := by
  have := leafRun_encodeTokens ⟨flags, .tapscript, checker, l.script⟩ (ts := l.tokens)
    (fun t ht => ⟨(l.tokens_direct t ht).1, (l.tokens_direct t ht).2.2⟩) []
    (ExecState.initial w weight)
  rw [List.append_nil] at this
  unfold leafEval
  exact congrArg (Except.map fun s : ExecState => s.stack) this

/-- An accepted witness stack (top first) of a leaf, with CLTV and CSV
active, satisfies the leaf's meaning under the checker's answers. -/
theorem eval_of_executeLeaf (l : Leaf) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {checker : SignatureChecker} {weight : Int} {w : List (List UInt8)}
    (h : executeLeaf flags checker weight l.script w = .ok ()) :
    l.Eval (Env.tapscript checker) w := by
  have hctx : TapContext ⟨flags, .tapscript, checker, l.script⟩ := ⟨rfl, hcltv, hcsv⟩
  have hready : Ready (ExecState.initial w weight) := ⟨rfl, rfl⟩
  unfold executeLeaf at h
  simp only [l.scan_script, reduceCtorEq, ite_false] at h
  split at h
  · cases h
  rename_i hsize
  rw [leafEval_script] at h
  cases hr : leafRunTokens ⟨flags, .tapscript, checker, l.script⟩ l.tokens
      (ExecState.initial w weight) with
  | error e => simp [hr, Except.map] at h
  | ok s' =>
    obtain ⟨s₁, h₁, h₂⟩ := leafRunTokens_append_eq_ok.mp hr
    obtain ⟨wb, r₁, st, hb, st₁, f₁⟩ := body_run_sound hctx hready
      (by simp [ExecState.initial]; omega) h₁
    have hlen := congrArg List.length st
    simp only [ExecState.initial, List.length_append] at hlen
    obtain ⟨wl, r₂, top, st', hl, st₂, f₂⟩ := l.last.run_sound hctx (hready.of_frame f₁)
      (by rw [st₁, f₁.1]; simp [ExecState.initial]; omega) h₂
    have hcond : s'.conditions = [] := (f₁.trans f₂).2.1
    simp only [hr, leafRun_nil, hcond, List.isEmpty_nil, ite_true, Except.map, st₂] at h
    cases r₂ with
    | cons x xs => simp at h
    | nil =>
      refine ⟨wb, wl, top, ?_, hb, hl, ?_⟩
      · have : (ExecState.initial w weight).stack = w := rfl
        rw [← this, st, ← st₁, st', List.append_nil]
      · by_cases htop : castToBool top = true
        · exact htop
        · simp [htop] at h

/-- A witness stack (top first) that satisfies a leaf's meaning is accepted,
given CLTV and CSV, accepted signature items of at least 50 bytes, room for
the leaf's peak above the stack, and validation weight at least the stack's
byte length. -/
theorem executeLeaf_of_eval (l : Leaf) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {checker : SignatureChecker} (henv : SigWeight (Env.tapscript checker)) {weight : Int}
    {w : List (List UInt8)} (hroom : w.length + l.peak ≤ 1000)
    (hweight : (weightOf w : Int) ≤ weight) (hev : l.Eval (Env.tapscript checker) w) :
    executeLeaf flags checker weight l.script w = .ok () := by
  have hctx : TapContext ⟨flags, .tapscript, checker, l.script⟩ := ⟨rfl, hcltv, hcsv⟩
  have hready : Ready (ExecState.initial w weight) := ⟨rfl, rfl⟩
  obtain ⟨wb, wl, top, rfl, hb, hl, htop⟩ := hev
  simp only [peak, List.length_append] at hroom
  rw [weightOf_append] at hweight
  obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := body_run_complete hctx henv hb hready (rest := wl)
    (by simp [ExecState.initial]) (by simp [ExecState.initial]; omega)
    (by simp only [ExecState.initial]; push_cast at hweight ⊢; omega)
  have hw₁ : (ExecState.initial (wb ++ wl) weight).validationWeight = weight := rfl
  obtain ⟨s₂, h₂, f₂, st₂, -⟩ := l.last.run_complete hctx henv hl (hready.of_frame f₁)
    (rest := []) (by simpa using st₁)
    (by rw [st₁, f₁.1]; simp [ExecState.initial]; omega)
    (by rw [hw₁] at w₁; push_cast at hweight ⊢; omega)
  have hr : leafRunTokens ⟨flags, .tapscript, checker, l.script⟩ l.tokens
      (ExecState.initial (wb ++ wl) weight) = .ok s₂ :=
    leafRunTokens_append_eq_ok.mpr ⟨s₁, h₁, h₂⟩
  have hcond : s₂.conditions = [] := (f₁.trans f₂).2.1
  unfold executeLeaf
  simp only [l.scan_script, reduceCtorEq, ite_false,
    show ¬ 1000 < (wb ++ wl).length by simp only [List.length_append]; omega]
  rw [leafEval_script]
  simp [hr, leafRun_nil, hcond, Except.map, st₂, htop]

/-- **Correctness of base-layer leaves.** With CLTV and CSV active, accepted
signature items of at least 50 bytes, room on the stack for the leaf's peak
and validation weight at least the stack's byte length, the base-layer leaf
execution accepts a witness stack (top first) exactly when the stack
satisfies the leaf's meaning. -/
theorem executeLeaf_iff (l : Leaf) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {checker : SignatureChecker} (henv : SigWeight (Env.tapscript checker)) {weight : Int}
    {w : List (List UInt8)} (hroom : w.length + l.peak ≤ 1000)
    (hweight : (weightOf w : Int) ≤ weight) :
    executeLeaf flags checker weight l.script w = .ok () ↔ l.Eval (Env.tapscript checker) w :=
  ⟨l.eval_of_executeLeaf hcltv hcsv, l.executeLeaf_of_eval hcltv hcsv henv hroom hweight⟩

/-! ## Reading a leaf's meaning fragment by fragment -/

/-- A leaf with no verify fragment holds exactly when its final fragment
leaves a true element on the whole stack. -/
theorem eval_nil {kind : LeafKind} {t : Tail} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind [] t).Eval env w ↔ ∃ top, t.eval env w top ∧ castToBool top = true := by
  constructor
  · rintro ⟨wb, wl, top, rfl, hb, hl, ht⟩
    obtain rfl : wb = [] := hb
    exact ⟨top, hl, ht⟩
  · rintro ⟨top, hl, ht⟩
    exact ⟨[], w, top, rfl, rfl, hl, ht⟩

/-- A leaf holds exactly when its first verify fragment accepts the top
items and the rest of the leaf holds on the remaining ones. -/
theorem eval_cons {kind : LeafKind} {f : Frag} {fs : List Frag} {t : Tail} {env : Env}
    {w : List (List UInt8)} :
    (Leaf.mk kind (f :: fs) t).Eval env w ↔
      ∃ wf wr, w = wf ++ wr ∧ f.eval env wf ∧ (Leaf.mk kind fs t).Eval env wr := by
  constructor
  · rintro ⟨wb, wl, top, rfl, ⟨wf, wr, rfl, hf, hr⟩, hl, ht⟩
    exact ⟨wf, wr ++ wl, by simp, hf, ⟨wr, wl, top, rfl, hr, hl, ht⟩⟩
  · rintro ⟨wf, _, rfl, hf, ⟨wr, wl, top, rfl, hr, hl, ht⟩⟩
    exact ⟨wf ++ wr, wl, top, by simp, ⟨wf, wr, rfl, hf, hr⟩, hl, ht⟩

/-- A leaf that starts with `<key> OP_CHECKSIGVERIFY` holds exactly when the
top item is a non-empty signature item accepted under the key and the rest
of the leaf holds on the remaining items. -/
theorem eval_sigVerify_cons {kind : LeafKind} {key : List UInt8} {hkey : key.length ≤ 75}
    {hne : key ≠ []} {fs : List Frag} {t : Tail} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind (Frag.sigVerify key hkey hne :: fs) t).Eval env w ↔
      ∃ sig wr, w = sig :: wr ∧ sig ≠ [] ∧ env.sigOk sig key = true ∧
        (Leaf.mk kind fs t).Eval env wr := by
  rw [eval_cons]
  constructor
  · rintro ⟨_, wr, rfl, ⟨sig, rfl, hsig, hok⟩, hr⟩
    exact ⟨sig, wr, rfl, hsig, hok, hr⟩
  · rintro ⟨sig, wr, rfl, hsig, hok, hr⟩
    exact ⟨[sig], wr, rfl, ⟨sig, rfl, hsig, hok⟩, hr⟩

/-- A leaf that starts with `fn <digest> OP_EQUALVERIFY` holds exactly when
the top item hashes to the digest and the rest of the leaf holds on the
remaining items. -/
theorem eval_hashVerify_cons {kind : LeafKind} {fn : HashFn} {digest : List UInt8}
    {hdig : digest.length ≤ 75} {fs : List Frag} {t : Tail} {env : Env}
    {w : List (List UInt8)} :
    (Leaf.mk kind (Frag.hashVerify fn digest hdig :: fs) t).Eval env w ↔
      ∃ x wr, w = x :: wr ∧ fn.apply x = digest ∧ (Leaf.mk kind fs t).Eval env wr := by
  rw [eval_cons]
  constructor
  · rintro ⟨_, wr, rfl, ⟨x, rfl, hx⟩, hr⟩
    exact ⟨x, wr, rfl, hx, hr⟩
  · rintro ⟨x, wr, rfl, hx, hr⟩
    exact ⟨[x], wr, rfl, ⟨x, rfl, hx⟩, hr⟩

/-- A leaf that is only `<key> OP_CHECKSIG` holds exactly on one non-empty
signature item accepted under the key. -/
theorem eval_sig_nil {kind : LeafKind} {key : List UInt8} {hkey : key.length ≤ 75}
    {hne : key ≠ []} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind [] (Tail.sig key hkey hne)).Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig key = true := by
  rw [eval_nil]
  constructor
  · rintro ⟨top, ⟨item, rfl, h⟩, ht⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨hitem, hok, rfl⟩
    · exact absurd ht (by decide)
    · exact ⟨item, rfl, hitem, hok⟩
  · rintro ⟨sig, rfl, hsig, hok⟩
    exact ⟨[1], ⟨sig, rfl, .inr ⟨hsig, hok, rfl⟩⟩, by decide⟩

/-- A leaf that is only `<n> OP_CHECKSEQUENCEVERIFY` or
`<n> OP_CHECKLOCKTIMEVERIFY` holds exactly on no items, when `n` is not zero
and the spend satisfies the lock time. -/
theorem eval_lock_nil {kind : LeafKind} {csv : Bool} {n : Nat} {hn : n < 2 ^ 31} {env : Env}
    {w : List (List UInt8)} :
    (Leaf.mk kind [] (Tail.lock csv n hn)).Eval env w ↔
      w = [] ∧ n ≠ 0 ∧ (if csv then env.sequenceOk n else env.lockTimeOk n) = true := by
  rw [eval_nil]
  constructor
  · rintro ⟨top, ⟨rfl, rfl, hok⟩, ht⟩
    rw [castToBool_encode_nat] at ht
    exact ⟨rfl, by simpa using ht, hok⟩
  · rintro ⟨rfl, hn0, hok⟩
    exact ⟨_, ⟨rfl, rfl, hok⟩, by rw [castToBool_encode_nat]; simpa using hn0⟩

end Leaf

end LeanScript.Pq
