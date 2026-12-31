import BtcLean.Script.Pq.Wayscript.Checker
import BtcLean.Script.Interpreter.ElementSize

/-!
  # Executing a native Waystone spend

  Waystone uses the whole control byte. Only 0xc2 invokes Wayscript. The
  interpreter below changes the three signature opcodes and restricts large
  operands before delegating ordinary tokens to BIP342. Its stack is top
  first, while the transaction stores the witness in wire order.

  Checked claims:
  * `charge_ok` characterizes the exact budget test, including equality.
  * `charge_empty` preserves a nonnegative budget on an empty signature.
  * `step_signature_stacks` identifies the suffix and alternate stack
    preserved by a successful signature check.
-/

namespace BtcLean.Script.Pq.Wayscript

open Interpreter

/-- Charge one signature operation, failing before cryptographic verification
when its price exceeds the remaining budget. -/
def charge (budget : Int) (tag : UInt8) (size : Nat) : Except ScriptError Int :=
  if budget < cost tag size then .error .tapscriptValidationWeight
  else .ok (budget - cost tag size)

/-- A charge succeeds precisely when the budget covers it, leaving the difference. -/
theorem charge_ok (budget remaining : Int) (tag : UInt8) (size : Nat) :
    charge budget tag size = .ok remaining ↔
      cost tag size ≤ budget ∧ budget - cost tag size = remaining := by
  unfold charge
  split <;> simp_all

/-- An empty signature leaves a nonnegative budget intact. -/
theorem charge_empty {budget : Int} (h : 0 ≤ budget) (tag : UInt8) :
    charge budget tag 0 = .ok budget := by simp [charge, cost_empty, h]

private def check (ctx : Context) (s : ExecState) (sig key : List UInt8) :
    Except ScriptError (Bool × ExecState) := do
  let tag :: _ := key | .error .pubkeyType
  if sig.isEmpty then return (false, s)
  let left ← charge s.validationWeight tag sig.length
  if defined tag then
    ctx.checker.checkSchnorr sig key (codeSeparatorPosition s)
  return (true, { s with validationWeight := left })

private def large (stack : List (List UInt8)) (i : Nat) : Bool :=
  stack[i]?.any fun item => 520 < item.length

/-- The indexed large-element test checks just the selected item, when present. -/
theorem large_eq (stack : List (List UInt8)) (i : Nat) :
    large stack i = stack[i]?.any (fun item => 520 < item.length) := rfl

/-- Whether an executed opcode would read or copy a large operand. Numeric
operands, MINIMALIF and the PICK/ROLL index already have stricter limits
in the interpreter. A move leaves just one copy, including on the altstack. -/
def forbidden (op : Opcode) (stack : List (List UInt8)) : Bool :=
  match op with
  | .dup | .ifDup | .tuck | .verify | .ripemd160 | .sha1 | .sha256 | .hash160 | .hash256 =>
    large stack 0
  | .twoDup | .equal _ => large stack 0 || large stack 1
  | .threeDup => large stack 0 || large stack 1 || large stack 2
  | .over => large stack 1
  | .twoOver => large stack 2 || large stack 3
  | .pick =>
    match stack with
    | x :: rest =>
      match readNumber x with
      | .ok n => n ≥ 0 && large rest n.toNat
      | .error _ => false
    | [] => false
  | _ => false

/-- Run one token, including the BIP342 checks in skipped branches. -/
def step (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    Except ScriptError ExecState := do
  if !s.conditions.all id || token.data.length > 520 then
    return ← Interpreter.step ctx token nextByte s
  let op := Opcode.ofByte token.opcode
  if forbidden op s.stack then throw .pushSize
  match op with
  | .checkSig verify =>
    let key :: sig :: rest := s.stack | .error .invalidStackOperation
    let (ok, next) ← check ctx s sig key
    if verify && !ok then throw .checkSigVerify
    checkStackSize { next with stack := if verify then rest else encodeBool ok :: rest }
  | .checkSigAdd =>
    let key :: counter :: sig :: rest := s.stack | .error .invalidStackOperation
    let n ← readNumber counter
    let (ok, next) ← check ctx s sig key
    checkStackSize { next with stack := ScriptNum.encode (if ok then n + 1 else n) :: rest }
  | _ => Interpreter.step ctx token nextByte s

private theorem check_alt {ctx : Context} {s next : ExecState} {sig key : List UInt8}
    {ok : Bool} (h : check ctx s sig key = .ok (ok, next)) : next.altStack = s.altStack := by
  unfold check at h
  split at h
  · split at h
    · cases h; rfl
    · rw [bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      dsimp only at h
      split at h
      · rw [bind_eq_ok] at h
        obtain ⟨_, _, h⟩ := h
        cases h
        rfl
      · cases h; rfl
  · cases h

/-- A successful executed signature opcode consumes its two or three operands,
leaves only small items above the old suffix and preserves the altstack. -/
theorem step_signature_stacks {ctx : Context} {s t : ExecState} {tok : Token} {n : Nat}
    (hx : s.conditions.all id = true) (hd : tok.data.length ≤ 520)
    (arity : Nat) (hop : (∃ v, Opcode.ofByte tok.opcode = .checkSig v ∧ arity = 2) ∨
      (Opcode.ofByte tok.opcode = .checkSigAdd ∧ arity = 3))
    (h : step ctx tok n s = .ok t) :
    t.stack.length + t.altStack.length ≤ 1000 ∧ t.altStack = s.altStack ∧
      ∃ out, ElementsFit out ∧ t.stack = out ++ s.stack.drop arity := by
  have small : ¬tok.data.length > 520 := by omega
  rcases hop with ⟨v, ho, rfl⟩ | ⟨ho, rfl⟩
  · simp only [step, hx, small, ho, forbidden, Bool.not_true, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i key sig rest hs
      rw [bind_eq_ok] at h
      obtain ⟨⟨ok, next⟩, hc, h⟩ := h
      dsimp only at h
      split at h
      · cases h
      · obtain ⟨rfl, hl⟩ := checkStackSize_eq_ok h
        refine ⟨hl, check_alt (next := next) hc, ?_⟩
        rw [hs]
        cases v
        · exact ⟨[encodeBool ok], by simp [encodeBool_length_le], rfl⟩
        · exact ⟨[], by simp, rfl⟩
    · cases h
  · simp only [step, hx, small, ho, forbidden, Bool.not_true, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i key counter sig rest hs
      rw [bind_eq_ok] at h
      obtain ⟨m, hm, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨⟨ok, next⟩, hc, h⟩ := h
      obtain ⟨rfl, hl⟩ := checkStackSize_eq_ok h
      refine ⟨hl, check_alt (next := next) hc, [ScriptNum.encode (if ok then m + 1 else m)], ?_, ?_⟩
      · refine elementsFit_cons.mpr ⟨encode_length_le_520 ?_, elementsFit_nil⟩
        have hmag := abs_lt.mp (abs_lt_of_readNumber hm)
        rw [abs_lt]
        split <;> omega
      · rw [hs]; rfl
    · cases h


private def run (ctx : Context) (rest : List UInt8) (offset : Nat) (s : ExecState) :
    Except ScriptError ExecState :=
  match rest with
  | [] => if s.conditions.isEmpty then .ok s else .error .unbalancedConditional
  | op :: tail =>
    match _h : Token.read op tail with
    | none => .error .badOpcode
    | some (token, after) =>
      let nextByte := offset + token.byteSize
      match step ctx token nextByte s with
      | .error e => .error e
      | .ok next => run ctx after nextByte next
termination_by rest.length
decreasing_by exact Token.read_progress _h

/-- Run the pre-scan before applying the initial stack limits. Normal
completion requires one true element, which may itself be large. -/
def execute (checker : SignatureChecker) (budget : Nat) (script : List UInt8)
    (stack : List (List UInt8)) : Except SpendError Unit := do
  match OpSuccessScan.scan script with
  | .found => return ()
  | .malformed => throw (.script .badOpcode)
  | .exhausted => pure ()
  if 1000 < stack.length then throw (.script .stackSize)
  if stack.any (fun item => 6000 < item.length) then throw (.script .pushSize)
  let ctx : Context := ⟨.all, .tapscript, checker, script⟩
  match run ctx script 0 (.initial stack budget) with
  | .error e => throw (.script e)
  | .ok s =>
    let [top] := s.stack | .error .cleanStack
    unless castToBool top do throw .evalFalse

/-- Verify the commitment and dispatch a native P2MR witness. The budget
counts the entire original witness, including any annex. -/
def verifyOutput (ctx : SpendContext) (root : List UInt8) : Except SpendError Unit := do
  let witness := ctx.tx.inputWitness ctx.index
  let control :: script :: stack := (Taproot.stripAnnex witness).reverse
    | .error .witnessProgramWitnessEmpty
  let some proof := MerkleProof.parse control | .error .taprootWrongControlSize
  unless proof.root script == root do throw .witnessProgramMismatch
  if proof.leafVersion != 0xc2 then return ()
  let checker := { ctx.signatureChecker none none with
    checkSchnorr := verifySignature ctx (leafPathHash script proof) }
  execute checker (witnessSerializedSize witness) script stack

/-- Verify the input at the transaction index under current Script rules
plus Waystone. The scriptSig, witness and spent program all come from the
same transaction context. Other output types retain their current rules. -/
def verifyInput (ctx : SpendContext) : Except SpendError Unit := do
  unless ctx.spentOutputs.length == ctx.tx.body.inputs.val.length do
    throw .witnessProgramMismatch
  let some input := ctx.input | .error .witnessProgramMismatch
  let some spent := ctx.spentOutputs[ctx.index]? | .error .witnessProgramMismatch
  Script.verifyScript .all ctx input.scriptSig.code.val spent.scriptPubKey.code.val
    (ctx.tx.inputWitness ctx.index)
  if let some root := program? spent then verifyOutput ctx root

end BtcLean.Script.Pq.Wayscript
