import LeanScript.Pq.SigRun
import LeanScript.Correctness
import LeanScript.Std.Spec

/-!
  # Verify fragments of a base-layer leaf

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  A base-layer leaf script is a straight line: verify fragments, each of
  which consumes witness items and leaves nothing, followed by one final
  fragment that leaves the script's result (`Tail`). A `Frag` is a verify
  fragment together with its proof against the base-layer interpreter: its
  tokens, the witness items it accepts (`eval`), and the two directions of
  the run. It is a record and not a closed list of cases, so another
  package can add a fragment by supplying the record, without a change
  here.

  The fragments defined here:

  * `Frag.sigVerify key`: `<key> OP_CHECKSIGVERIFY`. The key's length says
    which scheme checks the signature (`Script.Pq.keyScheme?`);
    `Frag.p521` and `Frag.shrincs` fix the length.
  * `Frag.hashVerify fn digest`: `fn <digest> OP_EQUALVERIFY`, a hash lock
    with no check of the preimage's size.
  * `Frag.ofCond c`: any signature-free `.verify` condition of the
    consensus condition language (`Cond Prim`), with its existing proof. A
    hash lock or a time lock from `LeanScript/Std`, and any combination of
    them, is used in a base-layer leaf this way.

  `SigWeight` is the one assumption the complete direction makes about the
  signature checker: an accepted signature item is at least 50 bytes, so it
  pays for its own validation weight. A P-521 item is 132 or 133 bytes. For
  SHRINCS it is a property of the verification parameter
  (`sigWeight_signatureChecker`).
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- Every signature item the checker accepts is at least 50 bytes long: it
pays for its 50 units of validation weight with its own witness bytes. -/
def SigWeight (env : Env) : Prop := ∀ sig key, env.sigOk sig key = true → 50 ≤ sig.length

/-- The answers of a spend with the signature answer replaced by a constant
failure: what a signature-free condition is evaluated under. -/
def muteEnv (env : Env) : Env := { env with sigOk := fun _ _ => false }

/-- A verify fragment of a base-layer leaf, with its proof. -/
structure Frag where
  /-- The tokens of the fragment. -/
  tokens : List Token
  /-- The witness items (top first) the fragment consumes and accepts under
  a spend. -/
  eval : Env → List (List UInt8) → Prop
  /-- Stack elements needed above the starting depth while it runs. -/
  peak : Nat
  /-- Witness items that satisfy the fragment, from material, if any. -/
  satisfy : Env → Material → Option (List (List UInt8))
  /-- The tokens are direct, and none is `OP_SUCCESSx` or
  `OP_CODESEPARATOR`. -/
  direct : ∀ t ∈ tokens,
    tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab
  /-- What the satisfier returns is accepted. -/
  satisfy_sound : ∀ {env : Env} {m : Material} {w : List (List UInt8)},
    satisfy env m = some w → eval env w
  /-- Completeness of the run: from a ready state whose stack is accepted
  items above `rest`, with room for the peak and weight for the items, the
  tokens run and leave `rest`, spending at most the items' byte length. -/
  run_complete : ∀ {ctx : Context} {s : ExecState} {w rest : List (List UInt8)},
    TapContext ctx → SigWeight (Env.tapscript ctx.checker) →
    eval (Env.tapscript ctx.checker) w → Ready s → s.stack = w ++ rest →
    s.stack.length + s.altStack.length + peak ≤ 1000 →
    (weightOf w : Int) ≤ s.validationWeight →
    ∃ s', leafRunTokens ctx tokens s = .ok s' ∧ Frame s s' ∧ s'.stack = rest ∧
      s.validationWeight ≤ s'.validationWeight + weightOf w
  /-- Soundness of the run: every successful run from a ready state consumed
  accepted items and left the rest. -/
  run_sound : ∀ {ctx : Context} {s s' : ExecState}, TapContext ctx → Ready s →
    s.stack.length + s.altStack.length ≤ 1000 → leafRunTokens ctx tokens s = .ok s' →
    ∃ w rest, s.stack = w ++ rest ∧ eval (Env.tapscript ctx.checker) w ∧ s'.stack = rest ∧
      Frame s s'

/-- The checker answers of a muted context are the muted answers. -/
theorem tapscript_mute (ctx : Context) :
    Env.tapscript (mute ctx).checker = muteEnv (Env.tapscript ctx.checker) := rfl

/-- The muted answers accept no signature, so every signature they accept
has any size. -/
theorem signatureSize_muteEnv (env : Env) : (muteEnv env).SignatureSize := by
  intro sig key h
  simp [muteEnv] at h

/-- A muted context is a tapscript context when the original is. -/
theorem tapContext_mute {ctx : Context} (h : TapContext ctx) : TapContext (mute ctx) := h

/-- The signature opcode tokens are direct and neither `OP_SUCCESSx` nor
`OP_CODESEPARATOR`. -/
theorem sigToken_direct (verify : Bool) :
    tokenIsDirect (sigToken verify) = true ∧ isOpSuccess (sigToken verify).opcode = false ∧
      (sigToken verify).opcode ≠ 0xab := by
  cases verify <;> decide

/-- A plain token is direct and neither `OP_SUCCESSx` nor `OP_CODESEPARATOR`. -/
theorem direct_of_plain {t : Token} (h : tokenIsPlain t = true) :
    tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab := by
  simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩

namespace Frag

/-- `<key> OP_CHECKSIGVERIFY` for a non-empty key of at most 75 bytes: one
non-empty signature item that the spend accepts under the key. -/
def sigVerify (key : List UInt8) (hkey : key.length ≤ 75) (hne : key ≠ []) : Frag where
  tokens := [pushToken key, sigToken true]
  eval env w := ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig key = true
  peak := 1
  satisfy env m :=
    (m.signature key).bind fun sig =>
      if sig ≠ [] ∧ env.sigOk sig key = true then some [sig] else none
  direct := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact direct_of_plain (pushToken_plain hkey)
    · exact sigToken_direct true
  satisfy_sound := by
    intro env m w h
    cases hsig : m.signature key with
    | none => simp [hsig] at h
    | some sig =>
      simp only [hsig, Option.bind_some] at h
      split at h
      · rename_i hok
        cases h
        exact ⟨sig, rfl, hok.1, hok.2⟩
      · cases h
  run_complete := by
    rintro ctx s w rest hctx hweight ⟨sig, rfl, hsig, hok⟩ hs hstack hroom hw
    have h50 := hweight _ _ hok
    simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hw
    refine ⟨_, (sig_run_eq_ok_iff hctx hkey hne true hs).mpr
      ⟨sig, rest, hstack, hroom, .inr ⟨hsig, by omega, Env.tapscript_sigOk_eq_true.mp hok,
        rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  run_sound := by
    intro ctx s s' hctx hs _ h
    obtain ⟨sig, rest, hstack, -, h⟩ := (sig_run_eq_ok_iff hctx hkey hne true hs).mp h
    rcases h with ⟨-, hv, -⟩ | ⟨hsig, -, hok, rfl⟩
    · cases hv
    · exact ⟨[sig], rest, hstack, ⟨sig, rfl, hsig, Env.tapscript_sigOk_eq_true.mpr hok⟩, rfl,
        ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `<key> OP_CHECKSIGVERIFY` for a 66-byte P-521 key. -/
def p521 (key : List UInt8) (hkey : key.length = 66) : Frag :=
  sigVerify key (by omega) (by rintro rfl; simp at hkey)

/-- `<key> OP_CHECKSIGVERIFY` for a 48-byte SHRINCS key. In an ECC leaf the
check always fails, since SHRINCS is not a key type there. -/
def shrincs (key : List UInt8) (hkey : key.length = 48) : Frag :=
  sigVerify key (by omega) (by rintro rfl; simp at hkey)

/-- Any signature-free, well-formed `.verify` condition of the consensus
condition language, evaluated under the muted answers of the spend. -/
def ofCond (c : Cond Prim .verify) (hwf : Cond.wellFormed Prim.spec .tapscript c = true)
    (hfree : SigFree (Cond.tokens Prim.spec .tapscript c)) : Frag where
  tokens := Cond.tokens Prim.spec .tapscript c
  eval env w := Cond.Eval Prim.spec (muteEnv env) c w true
  peak := Cond.peak Prim.spec c
  satisfy env m := Cond.satisfy Prim.spec (muteEnv env) m c
  direct := Cond.tokens_direct Prim.spec c hwf
  satisfy_sound := fun h => Cond.satisfy_sound Prim.spec _ _ c h
  run_complete := by
    intro ctx s w rest hctx _ hev hs hstack hroom hw
    obtain ⟨s', hrun, hframe, hst, hweight⟩ :=
      Cond.run_complete Prim.spec (tapContext_mute hctx)
        (signatureSize_muteEnv (Env.tapscript ctx.checker)) c hwf hev hs
        hstack hroom hw
    rw [runTokens_mute ctx hfree, ← leafRunTokens_eq_runTokens ctx hfree] at hrun
    exact ⟨s', hrun, hframe, by simpa [Out.push] using hst, hweight⟩
  run_sound := by
    intro ctx s s' hctx hs hroom h
    rw [leafRunTokens_eq_runTokens ctx hfree, ← runTokens_mute ctx hfree] at h
    obtain ⟨w, rest, v, hstack, hev, hst, hframe, -⟩ :=
      Cond.run_sound Prim.spec (tapContext_mute hctx) c hwf hs hroom h
    obtain rfl := Cond.eval_verify Prim.spec _ hev
    exact ⟨w, rest, hstack, hev, by simpa [Out.push] using hst, hframe⟩

end Frag

end LeanScript.Pq
