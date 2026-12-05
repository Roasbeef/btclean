import Tests.ScriptErrorCodes
import Tests.ScriptSpend
import Tests.PinnedFixture

/-!
  # Spends whose error names are measured with Bitcoin Core

  The spends whose expected error names were read from `interpreter.cpp`
  rather than taken from a Core data file, written as plain inputs that a
  program linked against Core can run unchanged: the 18 rows of
  `Tests/ScriptErrorCodes.lean` and their 9 flag-removed controls, and the 8
  Schnorr spends of `Tests/ScriptSpend.lean` with its empty-signature spend.

  Each spend records everything `VerifyScript` reads: the flags by Core's
  names, the scriptSig, the scriptPubKey, the witness, and the spending
  context. The context is Core's `BuildCreditingTransaction` over a
  scriptPubKey and value, and `BuildSpendingTransaction` over it, holding
  either the spend's own scriptSig and witness (the Schnorr spends, as
  `taprootSpendName` builds them) or empty ones (the error-code rows, whose
  `testContext` is built that way).

  `Tests/CoreErrorNames/Export.lean` prints these spends one per line;
  `Tests/CoreErrorNames/run.sh` runs them through Core v28.0 and records the
  result in `Tests/CoreErrorNames/CoreV28.lean`, which
  `Tests/CoreErrorNames.lean` compares with the Lean rule.
-/

namespace Tests.CoreErrorNames

open BtcLean BtcLean.Script Tests.ScriptSpend Tests.ScriptErrorCodes

/-- One spend, as the inputs Core's `VerifyScript` reads. -/
structure MeasuredSpend where
  /-- A stable name for the spend. -/
  id : String
  /-- The verification flags, by Core's test-data names. -/
  flags : List String
  /-- The scriptSig. -/
  scriptSig : List UInt8
  /-- The scriptPubKey being spent. -/
  scriptPubKey : List UInt8
  /-- The witness stack, bottom element first. -/
  witness : List (List UInt8)
  /-- The scriptPubKey of the crediting transaction's output. -/
  creditScriptPubKey : List UInt8
  /-- The value of the crediting transaction's output, in satoshis. -/
  value : Nat
  /-- Whether the spending transaction holds this spend's scriptSig and
  witness (otherwise it holds empty ones). -/
  spendCarriesInputs : Bool
  /-- The error name the existing test expects, read from `interpreter.cpp`. -/
  readName : String

/-- The consensus flags by Core's name: every one of them is `Flags.all`. -/
def consensusFlagNames : List String :=
  ["P2SH", "DERSIG", "NULLDUMMY", "CHECKLOCKTIMEVERIFY", "CHECKSEQUENCEVERIFY", "WITNESS",
    "TAPROOT"]

/-- The spending context of a spend: Core's crediting and spending
transactions as `MeasuredSpend` describes them. -/
def MeasuredSpend.context (s : MeasuredSpend) : Option SpendContext := do
  let credit ← creditingTx s.creditScriptPubKey s.value
  let spend ← if s.spendCarriesInputs then spendingTx credit s.scriptSig s.witness s.value
    else spendingTx credit [] [] s.value
  pure ⟨credit.body.outputs.val, 0, spend⟩

/-- The Lean rule's result name for the spend: `verifyScriptWith` under the
named flags in the spend's context. -/
def MeasuredSpend.leanName (s : MeasuredSpend) : String :=
  match VerifyFlags.ofNames s.flags, s.context with
  | some v, some ctx =>
    resultName (verifyScriptWith v.policy v.consensus ctx s.scriptSig s.scriptPubKey s.witness)
  | none, _ => "BAD FLAG NAME"
  | _, none => "TEST_ERROR: context"

/-- The witness as `N:` followed by its items in hexadecimal, comma-separated. -/
def witnessField (w : List (List UInt8)) : String :=
  s!"{w.length}:" ++ ",".intercalate (w.map PinnedFixture.toHex)

/-- The spend as one tab-separated line, the harness's input format. -/
def MeasuredSpend.line (s : MeasuredSpend) : String :=
  "\t".intercalate [s.id, ",".intercalate s.flags, PinnedFixture.toHex s.scriptSig,
    PinnedFixture.toHex s.scriptPubKey, witnessField s.witness,
    PinnedFixture.toHex s.creditScriptPubKey, toString s.value,
    if s.spendCarriesInputs then "1" else "0"]

/-- The flags of an error-code row, with its `dropFlag` removed for the
control. -/
def rowFlags (r : ErrorCodeRow) (control : Bool) : List String :=
  if control then r.flags.filter (some · != r.dropFlag) else r.flags

/-- An error-code row (or its control) as a spend in `testContext`'s shape. -/
def ofErrorCodeRow (index : Nat) (r : ErrorCodeRow) (control : Bool) : MeasuredSpend :=
  { id := s!"code-{index + 1}" ++ (if control then "-control" else "")
    flags := rowFlags r control
    scriptSig := []
    scriptPubKey := r.scriptPubKey
    witness := r.witness
    creditScriptPubKey := []
    value := 0
    spendCarriesInputs := false
    readName := if control then r.without else r.code }

/-- The 18 error-code rows, each followed by its control if it has one. -/
def errorCodeSpends : List MeasuredSpend :=
  builtRows.zipIdx.flatMap fun (r, i) =>
    ofErrorCodeRow i r false :: (if r.dropFlag.isSome then [ofErrorCodeRow i r true] else [])

/-- A Taproot spend of `program` with `witness`, in its own crediting and
spending transactions of value 1000, under every consensus flag. -/
def taprootSpend (id : String) (program : List UInt8) (witness : List (List UInt8))
    (readName : String) : MeasuredSpend :=
  { id, flags := consensusFlagNames, scriptSig := [], scriptPubKey := [0x51, 0x20] ++ program,
    witness, creditScriptPubKey := [0x51, 0x20] ++ program, value := 1000,
    spendCarriesInputs := true, readName }

/-- The Schnorr spends of `Tests/ScriptSpend.lean`: each signature on the key
path and through the tapscript leaf, then the empty tapscript signature. -/
def schnorrSpends : List MeasuredSpend :=
  match checkSigLeafOutput with
  | none => []
  | some (outputKey, control) =>
    (schnorrErrorCases.zipIdx.flatMap fun ((sig, name), i) =>
      [taprootSpend s!"schnorr-{i + 1}-keypath" generatorKey [sig] name,
        taprootSpend s!"schnorr-{i + 1}-tapscript" outputKey [sig, checkSigLeaf, control] name]) ++
    [taprootSpend "schnorr-empty-tapscript" outputKey [[], checkSigLeaf, control] "EVAL_FALSE"]

/-- Every measured spend. -/
def spends : List MeasuredSpend := errorCodeSpends ++ schnorrSpends

end Tests.CoreErrorNames
