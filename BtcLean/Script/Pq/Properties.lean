import BtcLean.Script.Interpreter.Properties
import BtcLean.Script.Pq.Spend

/-!
  # Properties of the base-layer rule

  What the rule's definitions give without looking inside a leaf script.

  Checked claims:
  * `leafStep_eq_step`, `leafStep_eq_step_of_skipped`: on a token that is
    not a signature opcode, and on every token of a skipped branch, the
    base-layer step is the consensus step.
  * `leafStep_checkSig`, `leafStep_checkSigAdd`: in an executing branch a
    signature opcode runs its base-layer form, then the stack-size check.
  * `leafStep_nextByte`: a step on a token other than `OP_CODESEPARATOR`
    does not depend on the byte offset after it.
  * `leafStep_stackCount_le`: a successful step leaves at most 1,000
    elements.
  * `leafRun_nil`, `leafRun_cons_of_read`: the run, one token at a time.
  * `verifyOutput_eq_ok_iff`: the rule accepts exactly when the witness is
    stack items, a script and a proof that parses and gives the program as
    the script's root, and the proof's leaf version names no kind, or names
    a kind that is not a disabled ECC leaf and whose execution accepts.
  * `verifyOutput_ecc_of_eccDisabled`: with ECC leaves disabled, a spend
    through an ECC leaf fails.
  * `verifyOutput_disableEcc_of_ne`: a spend whose proof does not carry the
    ECC leaf version gets the same verdict with ECC leaves disabled, so a
    PQC leaf, and a P-521 check inside it, is unaffected.
  * `verifyOutput_of_disableEcc`: disabling ECC leaves only removes
    accepted spends.
  * `verifyScript_consensus`: the base-layer rule only removes spends the
    consensus rule accepts.
  * `witnessProgram?_scriptPubKey`: the output script of a 32-byte root is
    a witness program of the rule's version.
  * `verifyScript_scriptPubKey_iff`: for such a script, under WITNESS, the
    rule for an input is the consensus rule and `verifyOutput` together.
-/

namespace BtcLean.Script.Pq

open BtcLean.Script.Interpreter

/-- Whether an opcode is one of the signature opcodes a base-layer leaf
runs in its own form: `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`, `OP_CHECKSIGADD`. -/
def isKeyedSigOp : Opcode → Bool
  | .checkSig _ => true
  | .checkSigAdd => true
  | _ => false

/-- On a token that is not a signature opcode the base-layer step is the
consensus step. -/
theorem leafStep_eq_step {ctx : Context} {token : Token} {nextByte : Nat} {s : ExecState}
    (h : isKeyedSigOp (Opcode.ofByte token.opcode) = false) :
    leafStep ctx token nextByte s = step ctx token nextByte s := by
  unfold leafStep
  split
  · split <;> simp_all [isKeyedSigOp]
  · rfl

/-- In a skipped branch the base-layer step is the consensus step. -/
theorem leafStep_eq_step_of_skipped {ctx : Context} {token : Token} {nextByte : Nat}
    {s : ExecState} (h : s.conditions.all id = false) :
    leafStep ctx token nextByte s = step ctx token nextByte s := by
  simp [leafStep, h]

/-- In an executing branch, `OP_CHECKSIG` (`0xac`) and `OP_CHECKSIGVERIFY`
(`0xad`) run the base-layer signature check, then the stack-size check. -/
theorem leafStep_checkSig {ctx : Context} {nextByte : Nat} {s : ExecState} (verify : Bool)
    (hexec : s.conditions.all id = true) :
    leafStep ctx ⟨if verify then 0xad else 0xac, []⟩ nextByte s =
      checkSigOp ctx verify s >>= checkStackSize := by
  cases verify
  · have h : Opcode.ofByte 0xac = .checkSig false := rfl
    simp [leafStep, hexec, h]
  · have h : Opcode.ofByte 0xad = .checkSig true := rfl
    simp [leafStep, hexec, h]

/-- In an executing branch, `OP_CHECKSIGADD` (`0xba`) runs the base-layer
signature check, then the stack-size check. -/
theorem leafStep_checkSigAdd {ctx : Context} {nextByte : Nat} {s : ExecState}
    (hexec : s.conditions.all id = true) :
    leafStep ctx ⟨0xba, []⟩ nextByte s = checkSigAddOp ctx s >>= checkStackSize := by
  have h : Opcode.ofByte 0xba = .checkSigAdd := rfl
  simp [leafStep, hexec, h]

/-- A base-layer step on a token other than `OP_CODESEPARATOR` does not
depend on the byte offset after the token. -/
theorem leafStep_nextByte {ctx : Context} {t : Token} (n m : Nat) (h : t.opcode ≠ 0xab)
    (s : ExecState) : leafStep ctx t n s = leafStep ctx t m s := by
  unfold leafStep
  split
  · split
    · rfl
    · rfl
    · exact step_nextByte n m h s
  · exact step_nextByte n m h s

/-- A base-layer step that succeeds leaves at most 1,000 elements on the
stack and altstack together. -/
theorem leafStep_stackCount_le {ctx : Context} {token : Token} {nextByte : Nat}
    {s s' : ExecState} (h : leafStep ctx token nextByte s = .ok s') :
    s'.stack.length + s'.altStack.length ≤ 1000 := by
  have hcheck : ∀ {r : Except ScriptError ExecState}, r >>= checkStackSize = .ok s' →
      s'.stack.length + s'.altStack.length ≤ 1000 := by
    intro r hr
    rw [bind_eq_ok] at hr
    obtain ⟨x, -, hx⟩ := hr
    obtain ⟨rfl, hle⟩ := checkStackSize_eq_ok hx
    exact hle
  unfold leafStep at h
  split at h
  · split at h
    · exact hcheck h
    · exact hcheck h
    · exact step_stackCount_le h
  · exact step_stackCount_le h

/-- At the end of a leaf script every conditional must be closed. -/
theorem leafRun_nil (ctx : Context) (s : ExecState) :
    leafRun ctx [] s = if s.conditions.isEmpty then .ok s else .error .unbalancedConditional := by
  rw [leafRun]

/-- When the next token reads, the run steps on it and continues with the
bytes after it. -/
theorem leafRun_cons_of_read {ctx : Context} {op : UInt8} {tail after : List UInt8}
    {token : Token} (s : ExecState) (h : Token.read op tail = some (token, after)) :
    leafRun ctx (op :: tail) s =
      match leafStep ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => leafRun ctx after next := by
  rw [leafRun]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

private theorem reverse_eq_cons_cons {w : List (List UInt8)} {c s : List UInt8}
    {stack : List (List UInt8)} : w.reverse = c :: s :: stack ↔ w = stack.reverse ++ [s, c] := by
  constructor
  · intro h; rw [← List.reverse_reverse w, h]; simp
  · rintro rfl; simp

/-- What `verifyOutput` does once the proof has shown the script to be a
leaf: nothing for a leaf version that names no kind, failure for a disabled
ECC leaf, and the leaf's execution otherwise. -/
def runLeaf (rule : Rule) (flags : Flags) (ctx : SpendContext) (weight : Int) (version : UInt8)
    (script : List UInt8) (stack : List (List UInt8)) : Except SpendError Unit :=
  match rule.leafKind? version with
  | none => .ok ()
  | some kind =>
    if kind = .ecc ∧ rule.eccDisabled = true then .error (.script .pubkeyType)
    else
      executeLeaf flags (signatureChecker rule kind ctx (tapleafHash version script)) weight
        script stack

/-- The base-layer rule accepts exactly when the witness is stack items
(bottom first), a script and a proof; the proof parses and its merkle walk
from the script gives the program; and `runLeaf` accepts the items under
the proof's leaf version, with the witness's serialized size plus 50 as
weight. -/
theorem verifyOutput_eq_ok_iff (rule : Rule) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) :
    verifyOutput rule flags ctx witness program = .ok () ↔
      ∃ proof script stack parsed, witness = stack.reverse ++ [script, proof] ∧
        MerkleProof.parse proof = some parsed ∧ parsed.root script = program ∧
        runLeaf rule flags ctx (witnessSerializedSize witness + 50) parsed.leafVersion script
          stack = .ok () := by
  unfold verifyOutput
  match hr : witness.reverse with
  | [] =>
    have : witness = [] := List.reverse_eq_nil_iff.mp hr
    subst this
    simp
  | [x] =>
    have : witness = [x] := by rw [← List.reverse_reverse witness, hr]; rfl
    subst this
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro proof script stack parsed h
    have := congrArg List.length h
    simp at this
  | proof :: script :: inputs =>
    have hw : witness = inputs.reverse ++ [script, proof] := reverse_eq_cons_cons.mp hr
    have huniq : ∀ p s' st, witness = st.reverse ++ [s', p] →
        p = proof ∧ s' = script ∧ st = inputs := by
      intro p s' st h
      rw [hw] at h
      have h₁ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h₁
      exact ⟨h₁.2.2.symm, h₁.2.1.symm, (List.reverse_inj.mp h₁.1).symm⟩
    dsimp only
    cases hp : MerkleProof.parse proof with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro p s' st parsed h hparse
      obtain ⟨rfl, -, -⟩ := huniq _ _ _ h
      rw [hp] at hparse; cases hparse
    | some parsed =>
      dsimp only
      by_cases hroot : parsed.root script = program
      · simp only [hroot, ne_eq, not_true_eq_false, ite_false]
        constructor
        · intro h
          exact ⟨proof, script, inputs, parsed, hw, hp, hroot, h⟩
        · rintro ⟨p, s', st, parsed', h, hparse, -, hrun⟩
          obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
          rw [hp] at hparse; cases hparse
          exact hrun
      · simp only [ne_eq, hroot, not_false_eq_true, ite_true, reduceCtorEq, false_iff,
          not_exists, not_and]
        intro p s' st parsed' h hparse hroot'
        obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
        rw [hp] at hparse; cases hparse
        exact absurd hroot' hroot

/-- With ECC leaves disabled, a revealed ECC leaf never runs: `runLeaf`
fails on the ECC leaf version. -/
theorem runLeaf_ecc_of_eccDisabled {rule : Rule} (hdis : rule.eccDisabled = true) (flags : Flags)
    (ctx : SpendContext) (weight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    runLeaf rule flags ctx weight rule.eccLeafVersion script stack =
      .error (.script .pubkeyType) := by
  have := rule.leafKind?_leafVersion .ecc
  simp only [Rule.leafVersion] at this
  simp [runLeaf, this, hdis]

/-- With ECC leaves disabled, a spend whose proof carries the ECC leaf
version is rejected. -/
theorem verifyOutput_ecc_of_eccDisabled {rule : Rule} (hdis : rule.eccDisabled = true)
    (flags : Flags) (ctx : SpendContext) {witness : List (List UInt8)} {proof script : List UInt8}
    {stack : List (List UInt8)} {parsed : MerkleProof}
    (hw : witness = stack.reverse ++ [script, proof])
    (hparse : MerkleProof.parse proof = some parsed)
    (hversion : parsed.leafVersion = rule.eccLeafVersion) (program : List UInt8) :
    verifyOutput rule flags ctx witness program ≠ .ok () := by
  rw [Ne, verifyOutput_eq_ok_iff]
  rintro ⟨proof', script', stack', parsed', h, hparse', -, hrun⟩
  rw [hw] at h
  have h₁ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h₁
  rw [← h₁.2.2, hparse] at hparse'
  cases hparse'
  rw [hversion, runLeaf_ecc_of_eccDisabled hdis] at hrun
  cases hrun

/-- On a leaf version other than the ECC leaf version, `runLeaf` gives the
same verdict with ECC leaves disabled. -/
theorem runLeaf_disableEcc_of_ne (rule : Rule) (flags : Flags) (ctx : SpendContext)
    (weight : Int) {version : UInt8} (hversion : version ≠ rule.eccLeafVersion)
    (script : List UInt8) (stack : List (List UInt8)) :
    runLeaf rule.disableEcc flags ctx weight version script stack =
      runLeaf rule flags ctx weight version script stack := by
  unfold runLeaf
  simp only [Rule.disableEcc_leafKind?, signatureChecker_disableEcc]
  cases hk : rule.leafKind? version with
  | none => rfl
  | some kind =>
    have hne : kind ≠ .ecc := by
      rintro rfl
      exact hversion ((rule.leafKind?_eq_some_iff _ _).mp hk)
    simp [hne]

/-- A spend whose proof does not carry the ECC leaf version gets the same
verdict with ECC leaves disabled. In particular a spend through a PQC leaf,
with whatever P-521 and SHRINCS checks it makes, is unaffected. -/
theorem verifyOutput_disableEcc_of_ne (rule : Rule) (flags : Flags) (ctx : SpendContext)
    {witness : List (List UInt8)} {proof script : List UInt8} {stack : List (List UInt8)}
    {parsed : MerkleProof} (hw : witness = stack.reverse ++ [script, proof])
    (hparse : MerkleProof.parse proof = some parsed)
    (hversion : parsed.leafVersion ≠ rule.eccLeafVersion) (program : List UInt8) :
    verifyOutput rule.disableEcc flags ctx witness program = .ok () ↔
      verifyOutput rule flags ctx witness program = .ok () := by
  have key : ∀ r : Rule, verifyOutput r flags ctx witness program = .ok () ↔
      parsed.root script = program ∧
        runLeaf r flags ctx (witnessSerializedSize witness + 50) parsed.leafVersion script
          stack = .ok () := by
    intro r
    rw [verifyOutput_eq_ok_iff]
    constructor
    · rintro ⟨proof', script', stack', parsed', h, hparse', hroot, hrun⟩
      rw [hw] at h
      have h₁ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h₁
      obtain ⟨hst, rfl, rfl⟩ := h₁
      rw [hparse] at hparse'
      cases hparse'
      rw [← List.reverse_inj.mp hst] at hrun
      exact ⟨hroot, hrun⟩
    · rintro ⟨hroot, hrun⟩
      exact ⟨proof, script, stack, parsed, hw, hparse, hroot, hrun⟩
  rw [key, key, runLeaf_disableEcc_of_ne rule flags ctx _ hversion]

/-- If `runLeaf` accepts with ECC leaves disabled, it accepts without. -/
theorem runLeaf_of_disableEcc {rule : Rule} {flags : Flags} {ctx : SpendContext} {weight : Int}
    {version : UInt8} {script : List UInt8} {stack : List (List UInt8)}
    (h : runLeaf rule.disableEcc flags ctx weight version script stack = .ok ()) :
    runLeaf rule flags ctx weight version script stack = .ok () := by
  by_cases hv : version = rule.eccLeafVersion
  · subst hv
    have h' := runLeaf_ecc_of_eccDisabled (rule := rule.disableEcc) rfl flags ctx weight script
      stack
    exact absurd (h'.symm.trans h) (by simp)
  · rwa [runLeaf_disableEcc_of_ne rule flags ctx weight hv] at h

/-- Disabling ECC leaves only removes accepted spends: a spend accepted
with ECC leaves disabled is accepted without. -/
theorem verifyOutput_of_disableEcc {rule : Rule} {flags : Flags} {ctx : SpendContext}
    {witness : List (List UInt8)} {program : List UInt8}
    (h : verifyOutput rule.disableEcc flags ctx witness program = .ok ()) :
    verifyOutput rule flags ctx witness program = .ok () := by
  rw [verifyOutput_eq_ok_iff] at h ⊢
  obtain ⟨proof, script, stack, parsed, hw, hparse, hroot, hrun⟩ := h
  exact ⟨proof, script, stack, parsed, hw, hparse, hroot, runLeaf_of_disableEcc hrun⟩

/-- The base-layer rule only removes spends: whatever it accepts, the
consensus rule accepts. -/
theorem verifyScript_consensus {rule : Rule} {flags : Flags} {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : verifyScript rule flags ctx scriptSig scriptPubKey witness = .ok ()) :
    Script.verifyScript flags ctx scriptSig scriptPubKey witness = .ok () := by
  unfold verifyScript at h
  split at h
  · cases h
  · assumption

/-- The script of a base-layer output with a 32-byte root is a witness
program of the rule's version whose program is the root. -/
theorem witnessProgram?_scriptPubKey (rule : Rule) {root : List UInt8} (h : root.length = 32) :
    witnessProgram? (scriptPubKey rule root) = some (rule.witnessVersion, root) := by
  have hv := rule.two_le_witnessVersion
  have hv' := rule.witnessVersion_le
  unfold scriptPubKey
  obtain ⟨op, hopdef⟩ : ∃ op, op = UInt8.ofNat (0x50 + rule.witnessVersion) := ⟨_, rfl⟩
  rw [← hopdef]
  have hop : op.toNat = 0x50 + rule.witnessVersion := by
    rw [hopdef]
    simp only [UInt8.toNat_ofNat']
    omega
  have hne : op ≠ 0 := by
    rintro rfl
    have h0 : (0 : UInt8).toNat = 0 := rfl
    omega
  have h20 : (0x20 : UInt8).toNat = 32 := rfl
  simp only [witnessProgram?, List.length_cons, h, hne, false_or, ite_false, hop, h20]
  split
  · simp
  · rename_i hc
    exact absurd ⟨by omega, by omega, ⟨by omega, by omega⟩, trivial⟩ hc

/-- For the script of a base-layer output with a 32-byte root, under
WITNESS, the base-layer rule for an input accepts exactly when the consensus
rule accepts and `verifyOutput` accepts the witness for the root. -/
theorem verifyScript_scriptPubKey_iff (rule : Rule) {flags : Flags} (hw : flags.witness = true)
    (ctx : SpendContext) (scriptSig : List UInt8) {root : List UInt8} (h : root.length = 32)
    (witness : List (List UInt8)) :
    verifyScript rule flags ctx scriptSig (scriptPubKey rule root) witness = .ok () ↔
      Script.verifyScript flags ctx scriptSig (scriptPubKey rule root) witness = .ok () ∧
        verifyOutput rule flags ctx witness root = .ok () := by
  unfold verifyScript
  rw [witnessProgram?_scriptPubKey rule h]
  cases Script.verifyScript flags ctx scriptSig (scriptPubKey rule root) witness with
  | error e => simp
  | ok u => simp [hw, h]

end BtcLean.Script.Pq
