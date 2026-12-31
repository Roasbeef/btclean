import BtcLean.Script.Pq.Wayscript

/-!
  # Wayscript with consuming reads of large operands

  This experiment uses the pinned interpreter for every token except the
  five hashes, equality and VERIFY. Those consume their operands in the
  ordinary interpreter. In particular no copy restriction is relaxed.

  The meter records attempted script steps and the large operand bytes
  presented to consuming operations. It includes a failing operation and
  the final truth test. It never checks a budget or influences a verdict.
  The byte count concerns stack operands, not the internal cost of a hash
  or signature check. The signature budget stays separate.
-/

namespace BtcLean.Script.Pq.Wayscript.Destructive

/-- The extra operations that may consume a large operand. -/
def consumes : Opcode → Bool
  | .verify | .equal _ | .ripemd160 | .sha1 | .sha256 | .hash160 | .hash256 => true
  | _ => false

/-- Run consuming operations with the normal BIP342 dispatch, including
skipped branches and push limits. All other tokens use the pinned rule. -/
def step (ctx : Context) (tok : Token) (n : Nat) (s : ExecState) : Except ScriptError ExecState :=
  if consumes (Opcode.ofByte tok.opcode) then Interpreter.step ctx tok n s
  else Wayscript.step ctx tok n s

/-- The number of stack arguments presented to a variable-length read.
CHECKSIGADD includes its counter. An invalid counter can end execution
before the signature is inspected, so this charge is conservative. -/
def arity : Opcode → Nat
  | .checkSigAdd => 3
  | .checkSig _ | .equal _ => 2
  | .verify | .ripemd160 | .sha1 | .sha256 | .hash160 | .hash256 => 1
  | _ => 0

/-- Assign weight only to elements above the 520-byte boundary. -/
def weight (f : List UInt8 → Nat) (x : List UInt8) : Nat :=
  if 520 < x.length then f x else 0

/-- The total weight of the large items on one stack, counting occurrences. -/
def mass (f : List UInt8 → Nat) (xs : List (List UInt8)) : Nat :=
  (xs.map (weight f)).sum

/-- Both stacks own their large items, even during a move to the altstack. -/
def live (f : List UInt8 → Nat) (s : ExecState) : Nat :=
  mass f s.stack + mass f s.altStack

/-- Charge before attempting a consuming opcode. Skipped branches and
oversize pushes never reach an operand read. -/
def operands (tok : Token) (s : ExecState) : List (List UInt8) :=
  if s.conditions.all id && tok.data.length ≤ 520 then
    s.stack.take (arity (Opcode.ofByte tok.opcode))
  else []

/-- The total weight of the large operands offered to this opcode. -/
def reads (f : List UInt8 → Nat) (tok : Token) (s : ExecState) : Nat :=
  mass f (operands tok s)

/-- Execution result and work observed before termination, including rejection. -/
structure Report where
  /-- The interpreter's verdict. -/
  verdict : Except SpendError Unit
  /-- Large operand bytes offered to the consuming opcodes and final test. -/
  largeBytes : Nat := 0
  /-- The same charges including small operands. -/
  operandBytes : Nat := 0
  /-- Number of token attempts after the OP_SUCCESS scan. -/
  steps : Nat := 0

/-- Add one attempted operation to the rest of the execution. -/
def Report.record (r : Report) (tok : Token) (s : ExecState) : Report :=
  { r with
    steps := r.steps + 1
    largeBytes := r.largeBytes + reads List.length tok s
    operandBytes := r.operandBytes + ((operands tok s).map List.length).sum }

/-- The last truth test may read one large item even when it rejects. -/
def finish (s : ExecState) : Report :=
  if !s.conditions.isEmpty then { verdict := .error (.script .unbalancedConditional) }
  else match s.stack with
    | [x] => { verdict := if castToBool x then .ok () else .error .evalFalse
               largeBytes := weight List.length x
               operandBytes := x.length }
    | _ => { verdict := .error .cleanStack }

/-- Execute a suffix and record work on all exits, including malformed scripts. -/
def run (ctx : Context) (rest : List UInt8) (offset : Nat) (s : ExecState) : Report :=
  match rest with
  | [] => finish s
  | op :: tail =>
    match _h : Token.read op tail with
    | none => { verdict := .error (.script .badOpcode), steps := 1 }
    | some (tok, after) =>
      let n := offset + tok.byteSize
      let result : Report := match step ctx tok n s with
        | .error e => { verdict := .error (.script e) }
        | .ok t => run ctx after n t
      result.record tok s
termination_by rest.length
decreasing_by exact Token.read_progress _h

/-- Evaluate a leaf on its top-first arguments with the pinned scan and limits. -/
def execute (checker : SignatureChecker) (budget : Nat) (script : List UInt8)
    (stack : List (List UInt8)) : Report :=
  match OpSuccessScan.scan script with
  | .found => { verdict := .ok () }
  | .malformed => { verdict := .error (.script .badOpcode) }
  | .exhausted =>
    if 1000 < stack.length then { verdict := .error (.script .stackSize) }
    else if stack.any (fun item => 6000 < item.length) then
      { verdict := .error (.script .pushSize) }
    else run ⟨.all, .tapscript, checker, script⟩ script 0 (.initial stack budget)

/-- Verify a native P2MR opening and execute only a Wayscript leaf. The checker
uses the concrete component verifiers and the complete transaction context. -/
def verifyOutput (ctx : SpendContext) (root : List UInt8) : Report :=
  let witness := ctx.tx.inputWitness ctx.index
  match (Taproot.stripAnnex witness).reverse with
  | control :: script :: stack =>
    match MerkleProof.parse control with
    | none => { verdict := .error .taprootWrongControlSize }
    | some proof =>
      if proof.root script != root then { verdict := .error .witnessProgramMismatch }
      else if proof.leafVersion != 0xc2 then { verdict := .ok () }
      else
        let checker := { ctx.signatureChecker none none with
          checkSchnorr := verifySignature ctx (leafPathHash script proof) }
        execute checker (witnessSerializedSize witness) script stack
  | _ => { verdict := .error .witnessProgramWitnessEmpty }

/-- Apply the ordinary input checks and measure just the experimental P2MR
execution. All other output types retain their original verdict. -/
def verifyInput (ctx : SpendContext) : Report :=
  if ctx.spentOutputs.length != ctx.tx.body.inputs.val.length then
    { verdict := .error .witnessProgramMismatch }
  else match ctx.input, ctx.spentOutputs[ctx.index]? with
    | some input, some spent =>
      match Script.verifyScript .all ctx input.scriptSig.code.val spent.scriptPubKey.code.val
          (ctx.tx.inputWitness ctx.index) with
      | .error e => { verdict := .error e }
      | .ok () =>
        match program? spent with
        | some root => verifyOutput ctx root
        | none => { verdict := .ok () }
    | _, _ => { verdict := .error .witnessProgramMismatch }

end BtcLean.Script.Pq.Wayscript.Destructive
