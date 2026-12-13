import BtcLean.Script.Interpreter.Eval

/-!
  # The interpreter of a base-layer leaf

  A base-layer leaf runs under BIP342's rules with one change: the
  signature opcodes ask the leaf's checker about every non-empty key,
  whatever its length, where BIP342 asks only about 32-byte keys and lets a
  non-empty signature for any other non-empty key succeed unverified (its
  unknown key types). Which lengths are key types, and how each is
  verified, is the checker's business (`Pq.signatureChecker`).

  `leafStep` is one iteration of the loop. In an executing branch a token
  that is `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` or `OP_CHECKSIGADD` runs the
  base-layer form of the opcode, followed by the consensus stack-size
  check. Every other token, and every token in a skipped branch, is handed
  unchanged to the consensus `Interpreter.step`, which a leaf runs under
  `SigVersion.tapscript`.

  The base-layer signature check (`checkKeyedSignature`) keeps BIP342's
  order and budget: a non-empty signature spends 50 units of validation
  weight and aborts when the budget goes negative; an empty key aborts; a
  non-empty signature aborts with the checker's error unless the checker
  accepts it; an empty signature gives false without consulting the
  checker. The checker is asked through its `checkSchnorr` field, the one
  the consensus interpreter asks about 32-byte keys.

  `leafRun` is `Interpreter.run` over `leafStep`, and `leafEval` runs a
  script from its start under `SigVersion.tapscript`.
-/

namespace BtcLean.Script.Pq

open BtcLean.Script.Interpreter

/-- One base-layer signature check for `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`
and `OP_CHECKSIGADD`: fail, or report whether the signature verified, with
the updated budget. -/
def checkKeyedSignature (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    Except ScriptError (Bool × ExecState) :=
  let success := !sig.isEmpty
  let weight := if success then s.validationWeight - 50 else s.validationWeight
  if success && decide (weight < 0) then .error .tapscriptValidationWeight else
  let s := { s with validationWeight := weight }
  if pubkey.isEmpty then .error .pubkeyType else
  if success then
    match ctx.checker.checkSchnorr sig pubkey (codeSeparatorPosition s) with
    | .ok () => .ok (true, s)
    | .error e => .error e
  else .ok (false, s)

/-- `OP_CHECKSIG` (`verify = false`) and `OP_CHECKSIGVERIFY`
(`verify = true`) on `(sig pubkey -- bool)` in a base-layer leaf. -/
def checkSigOp (ctx : Context) (verify : Bool) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | pubkey :: sig :: rest =>
    match checkKeyedSignature ctx s sig pubkey with
    | .error e => .error e
    | .ok (success, s) =>
      if verify then
        if success then .ok { s with stack := rest } else .error .checkSigVerify
      else .ok { s with stack := encodeBool success :: rest }
  | _ => .error .invalidStackOperation

/-- `OP_CHECKSIGADD (sig n pubkey -- n + success)` in a base-layer leaf. -/
def checkSigAddOp (ctx : Context) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | pubkey :: num :: sig :: rest =>
    match readNumber num with
    | .error e => .error e
    | .ok n =>
      match checkKeyedSignature ctx s sig pubkey with
      | .error e => .error e
      | .ok (success, s) =>
        .ok { s with stack := ScriptNum.encode (n + if success then 1 else 0) :: rest }
  | _ => .error .invalidStackOperation

/-- One iteration of a base-layer leaf's loop on a parsed token: the
base-layer signature opcodes in an executing branch, the consensus step
otherwise. -/
def leafStep (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    Except ScriptError ExecState :=
  if s.conditions.all id = true ∧ token.data.length ≤ 520 then
    match Opcode.ofByte token.opcode with
    | .checkSig verify => checkSigOp ctx verify s >>= checkStackSize
    | .checkSigAdd => checkSigAddOp ctx s >>= checkStackSize
    | _ => step ctx token nextByte s
  else step ctx token nextByte s

/-- Run the remaining bytes of a base-layer leaf from a state: one token per
step, then the balanced-conditional check at the end. -/
def leafRun (ctx : Context) (rest : List UInt8) (s : ExecState) : Except ScriptError ExecState :=
  match rest with
  | [] => if s.conditions.isEmpty then .ok s else .error .unbalancedConditional
  | op :: tail =>
    match _h : Token.read op tail with
    | none => .error .badOpcode
    | some (token, after) =>
      match leafStep ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => leafRun ctx after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

/-- Run a base-layer leaf script from its start on a stack (top element
first) and return the final stack, or the reason it failed. -/
def leafEval (flags : Flags) (checker : SignatureChecker) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  (leafRun ⟨flags, .tapscript, checker, script⟩ script
    (ExecState.initial stack validationWeight)).map (·.stack)

end BtcLean.Script.Pq
