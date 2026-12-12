import LeanScript.Run
import LeanScript.Std.Steps
import BtcLean.Script.Pq

/-!
  # Running token lists in a base-layer leaf

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  The base-layer counterpart of `Run.lean`. `leafRunTokens` folds the
  base-layer step `leafStep` over a token list, and `leafRun_encodeTokens`
  shows that running the encoded bytes of direct tokens without
  `OP_CODESEPARATOR` is running the tokens, then the rest of the script.

  Two facts carry results proved for the consensus interpreter over to a
  base-layer leaf. A token list with no signature opcode (`SigFree`) runs
  the same under both interpreters (`leafRunTokens_eq_runTokens`), and it
  runs the same under a checker whose signature answer has been replaced
  by a constant failure (`runTokens_mute`), because nothing in it asks for
  a signature. Together they let a signature-free consensus fragment, with
  its proof, be used inside a base-layer leaf whatever the leaf's
  signature checker accepts.

  Checked claims:
  * `leafRunTokens_append_eq_ok`: a concatenation runs to a state exactly
    when its parts run in sequence.
  * `leafRun_encodeTokens`: running encoded direct tokens followed by more
    bytes is running the tokens, then the rest.
  * `leafRunTokens_eq_runTokens`: signature-free tokens run as the
    consensus interpreter runs them.
  * `runTokens_mute`: signature-free tokens run the same under the muted
    checker.
  * `leafStep_of_execute`, `leafStep_of_execute_error`: a step on a
    signature-free token in an executing tapscript branch is its opcode's
    `execute`, then the stack-size check.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq

/-- Run a list of tokens with the base-layer step, one after another,
stopping at the first failure. -/
def leafRunTokens (ctx : Context) (ts : List Token) (s : ExecState) :
    Except ScriptError ExecState :=
  ts.foldlM (fun s t => leafStep ctx t 0 s) s

/-- Whether an opcode asks the signature checker for nothing: every opcode
but `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`, `OP_CHECKSIGADD`, `OP_CHECKMULTISIG`
and `OP_CHECKMULTISIGVERIFY`. -/
def sigFreeOp : Opcode → Bool
  | .checkSig _ => false
  | .checkSigAdd => false
  | .checkMultiSig _ => false
  | _ => true

/-- A token list with no signature opcode. -/
def SigFree (ts : List Token) : Prop := ∀ t ∈ ts, sigFreeOp (Opcode.ofByte t.opcode) = true

/-- A context whose signature answer is a constant failure: the lock-time
answers, the flags and the script are unchanged. -/
def mute (ctx : Context) : Context :=
  { ctx with checker := { ctx.checker with checkSchnorr := fun _ _ _ => .error .schnorrSig } }

/-- Running no tokens returns the state. -/
@[simp] theorem leafRunTokens_nil (ctx : Context) (s : ExecState) :
    leafRunTokens ctx [] s = .ok s := rfl

/-- Running a token list steps its head, then runs the rest. -/
theorem leafRunTokens_cons (ctx : Context) (t : Token) (ts : List Token) (s : ExecState) :
    leafRunTokens ctx (t :: ts) s = leafStep ctx t 0 s >>= leafRunTokens ctx ts := rfl

/-- A concatenation runs to a state exactly when the first list runs to some
state from which the second runs to it. -/
theorem leafRunTokens_append_eq_ok {ctx : Context} {ts us : List Token} {s s' : ExecState} :
    leafRunTokens ctx (ts ++ us) s = .ok s' ↔
      ∃ s₁, leafRunTokens ctx ts s = .ok s₁ ∧ leafRunTokens ctx us s₁ = .ok s' := by
  have : leafRunTokens ctx (ts ++ us) s = leafRunTokens ctx ts s >>= leafRunTokens ctx us := by
    simp only [leafRunTokens, List.foldlM_append]
    rfl
  rw [this, bind_eq_ok]

/-- Running a single token is one step. -/
theorem leafRunTokens_singleton (ctx : Context) (t : Token) (s : ExecState) :
    leafRunTokens ctx [t] s = leafStep ctx t 0 s := by
  rw [leafRunTokens_cons]
  cases leafStep ctx t 0 s <;> rfl

/-- Running encoded direct tokens without `OP_CODESEPARATOR`, followed by
more bytes, runs the tokens and then the remaining bytes. -/
theorem leafRun_encodeTokens (ctx : Context) {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ t.opcode ≠ 0xab) (q : List UInt8) (s : ExecState) :
    leafRun ctx (encodeTokens ts ++ q) s =
      match leafRunTokens ctx ts s with
      | .ok s' => leafRun ctx q s'
      | .error e => .error e := by
  induction ts generalizing s with
  | nil => simp [encodeTokens]
  | cons t ts ih =>
    obtain ⟨hd, hsep⟩ := h t (by simp)
    rw [encodeTokens_cons, List.cons_append, List.append_assoc,
      leafRun_cons_of_read s (read_of_tokenIsDirect hd _), leafStep_nextByte _ 0 hsep,
      leafRunTokens_cons]
    cases leafStep ctx t 0 s with
    | error e => rfl
    | ok s₁ => exact ih (fun u hu => h u (by simp [hu])) s₁

/-- A signature-free opcode is none of the base layer's signature opcodes. -/
theorem isKeyedSigOp_of_sigFreeOp {op : Opcode} (h : sigFreeOp op = true) :
    isKeyedSigOp op = false := by
  cases op <;> first | rfl | simp [sigFreeOp] at h

/-- Signature-free tokens run in a base-layer leaf as the consensus
interpreter runs them. -/
theorem leafRunTokens_eq_runTokens (ctx : Context) {ts : List Token} (h : SigFree ts)
    (s : ExecState) : leafRunTokens ctx ts s = LeanScript.runTokens ctx ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [leafRunTokens_cons, runTokens_cons,
      leafStep_eq_step (isKeyedSigOp_of_sigFreeOp (h t (by simp)))]
    cases step ctx t 0 s with
    | error e => rfl
    | ok s₁ => exact ih (fun u hu => h u (by simp [hu])) s₁

/-- A step on a signature-free token does not depend on the checker's
signature answer. -/
theorem step_mute (ctx : Context) {t : Token} (h : sigFreeOp (Opcode.ofByte t.opcode) = true)
    (n : Nat) (s : ExecState) : step (mute ctx) t n s = step ctx t n s := by
  have hx : ∀ s, execute (mute ctx) t.data n (Opcode.ofByte t.opcode) s =
      execute ctx t.data n (Opcode.ofByte t.opcode) s := by
    intro s
    generalize Opcode.ofByte t.opcode = op at h
    cases op <;> first | rfl | simp [sigFreeOp] at h
  unfold step dispatch
  simp only [hx]
  rfl

/-- Signature-free tokens run the same under the muted checker. -/
theorem runTokens_mute (ctx : Context) {ts : List Token} (h : SigFree ts) (s : ExecState) :
    LeanScript.runTokens (mute ctx) ts s = LeanScript.runTokens ctx ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [runTokens_cons, runTokens_cons, step_mute ctx (h t (by simp))]
    cases step ctx t 0 s with
    | error e => rfl
    | ok s₁ => exact ih (fun u hu => h u (by simp [hu])) s₁

/-- In an executing tapscript branch, a base-layer step on a signature-free,
non-disabled token of at most 520 bytes whose opcode executes to a state is
the stack-size check on that state. -/
theorem leafStep_of_execute {ctx : Context} {t : Token} {n : Nat} {s s₁ : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hfree : sigFreeOp (Opcode.ofByte t.opcode) = true)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok s₁) :
    leafStep ctx t n s = checkStackSize s₁ := by
  rw [leafStep_eq_step (isKeyedSigOp_of_sigFreeOp hfree)]
  exact step_of_execute hv hexec hsize hdis hx

/-- In an executing tapscript branch, a base-layer step on a signature-free
token whose opcode fails fails. -/
theorem leafStep_of_execute_error {ctx : Context} {t : Token} {n : Nat} {s : ExecState}
    {e : ScriptError} (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hfree : sigFreeOp (Opcode.ofByte t.opcode) = true)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .error e) :
    leafStep ctx t n s = .error e := by
  rw [leafStep_eq_step (isKeyedSigOp_of_sigFreeOp hfree)]
  exact step_of_execute_error hv hexec hsize hdis hx

/-- A direct push of at most 75 bytes is signature-free. -/
theorem pushToken_sigFree {data : List UInt8} (h : data.length ≤ 75) :
    sigFreeOp (Opcode.ofByte (pushToken data).opcode) = true := by
  have hop : (UInt8.ofNat data.length).toNat ≤ 0x4e := by simp; omega
  simp [pushToken, Opcode.ofByte_of_le hop, sigFreeOp]

end LeanScript.Pq
