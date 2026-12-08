import BtcLean.Script.Spend.ScriptPathSpend
import BtcLean.Script.Spend.MultisigSpend

/-!
  # Completeness of spends that execute `OP_CODESEPARATOR`

  The sign-then-spend theorems of `ScriptPathSpend.lean` and the ECDSA
  modules cover scripts that execute no `OP_CODESEPARATOR`. An executed
  separator changes what a later signature commits to, and this module
  proves one concrete script of each kind complete.

  * Tapscript. BIP342 makes a signature commit to the opcode position of
    the last executed `OP_CODESEPARATOR`, `0xFFFFFFFF` if none. For the
    leaf `OP_CODESEPARATOR <pubkey> OP_CHECKSIG` the separator is opcode 0,
    so the interpreter records position 0 and the signer signs the BIP341
    signature hash with the BIP342 extension at code-separator position 0.
  * Legacy and witness v0. The script code a signature commits to is the
    script after the last executed separator. For
    `OP_CODESEPARATOR <pubkey> OP_CHECKSIG` that is `<pubkey> OP_CHECKSIG`,
    the pay-to-pubkey script, so the signer signs the legacy or BIP143
    signature hash over it. Legacy `FindAndDelete` removes nothing from it,
    for the reason `P2pkSpend.lean` gives: a DER signature is never a SEC1
    key. The script is proved as a bare scriptPubKey and as a P2WSH
    witness script; for P2WSH, as for the P2WSH multisig theorems, the
    SHA-256 of the witness script being true as a stack element (a check
    Core makes on the scriptPubKey's push) is a hypothesis.

  Checked claims:
  * `checkSignature_tapscript_codeSeparatorPosition`: a tapscript signature
    check on a 32-byte key asks the checker at the code-separator position
    the state records, whatever separator was executed.
  * `scan_codeSeparatorTapscript`: the `OP_SUCCESSx` pre-scan of
    `OP_CODESEPARATOR <pubkey> OP_CHECKSIG` finds no success opcode.
  * `executeWitnessScript_codeSeparatorTapscript`: tapscript execution of
    that script on a non-empty signature of at most 520 bytes, with a
    validation weight of at least 50, succeeds when the checker's Schnorr
    answer at code-separator position 0 is success.
  * `signatureChecker_checkSchnorr_signWithNonce_codeSeparator`: the
    tapscript checker accepts a BIP340 signature made with `d` over the
    leaf's signature hash at a code-separator position under the key `d⋅G`.
  * `verifyScript_codeSeparatorTapscript`,
    `scriptCheck_codeSeparatorTapscript`: the script-path spend of that
    leaf, signed with the leaf's key over the signature hash at
    code-separator position 0, passes `verifyScript` and `scriptCheck`.
  * `eval_codeSeparatorPayToPubKeyScript`: under a legacy or witness v0
    signature version, `OP_CODESEPARATOR <pubkey> OP_CHECKSIG` on the stack
    `sig` leaves the checker's ECDSA verdict over the script code
    `<pubkey> OP_CHECKSIG`.
  * `witnessProgram?_codeSeparatorPayToPubKeyScript`,
    `isPayToScriptHash_codeSeparatorPayToPubKeyScript`: that script is
    neither a witness program nor P2SH.
  * `verifyScript_codeSeparatorPayToPubKey`,
    `scriptCheck_codeSeparatorPayToPubKey`: the bare scriptPubKey spent by
    the push of a signature from `Ecdsa.sign` over the legacy signature
    hash with script code `<pubkey> OP_CHECKSIG` passes under every flag
    set, given an empty witness under WITNESS.
  * `verifyScript_payToWitnessScriptHashCodeSeparator`,
    `scriptCheck_payToWitnessScriptHashCodeSeparator`: the P2WSH spend with
    that witness script and a signature `EcdsaSigned` over the BIP143
    signature hash with script code `<pubkey> OP_CHECKSIG` passes under
    every flag set.
-/

namespace BtcLean.Script

open Secp256k1 Secp256k1.Point

/-- The single-key tapscript with a leading code separator,
`OP_CODESEPARATOR <pubkey> OP_CHECKSIG`: the opcode `0xab`, then the
single-key tapscript. -/
def codeSeparatorTapscript (pubkey : List UInt8) : List UInt8 :=
  0xab :: singleKeyTapscript pubkey

/-- A tapscript signature check on a 32-byte key: an empty signature is a
miss; a non-empty one costs 50 weight, fails when the budget goes negative,
and otherwise fails with the error the Schnorr check at the state's
code-separator position reports, or is a hit when that check passes. -/
theorem checkSignature_tapscript_codeSeparatorPosition {ctx : Context} {s : ExecState}
    {sig key : List UInt8} (hv : ctx.sigVersion = .tapscript) (hkey : key.length = 32) :
    Interpreter.checkSignature ctx s sig key =
      if sig = [] then .ok (false, s)
      else if s.validationWeight - 50 < 0 then .error .tapscriptValidationWeight
      else match ctx.checker.checkSchnorr sig key (Interpreter.codeSeparatorPosition s) with
        | .ok () => .ok (true, { s with validationWeight := s.validationWeight - 50 })
        | .error e => .error e := by
  have hkne : key.isEmpty = false := by
    cases key with
    | nil => simp at hkey
    | cons _ _ => rfl
  unfold Interpreter.checkSignature
  rw [hv]
  by_cases hs : sig = []
  · subst hs
    simp [hkne]
  · have hsne : sig.isEmpty = false := by
      cases sig with
      | nil => exact absurd rfl hs
      | cons _ _ => rfl
    by_cases hw : s.validationWeight - 50 < 0
    · simp [hs, hsne, hw]
    · simp only [hsne, Bool.not_false, ite_true, Bool.true_and, hw, decide_false,
        Bool.false_eq_true, ite_false, hkne, hkey, hs]
      have hp : Interpreter.codeSeparatorPosition
          { s with validationWeight := s.validationWeight - 50 } =
            Interpreter.codeSeparatorPosition s := rfl
      simp only [hp, decide_true, Bool.true_and, ite_true]
      cases ctx.checker.checkSchnorr sig key (Interpreter.codeSeparatorPosition s) <;> rfl

/-- The BIP342 `OP_SUCCESSx` pre-scan of `OP_CODESEPARATOR <pubkey>
OP_CHECKSIG`, for a 32-byte key, reads the whole script and finds no success
opcode. -/
theorem scan_codeSeparatorTapscript {pubkey : List UInt8} (hpubkey : pubkey.length = 32) :
    OpSuccessScan.scan (codeSeparatorTapscript pubkey) = .exhausted := by
  rw [OpSuccessScan.scan_eq_iff]
  refine ⟨[], ?_, trivial⟩
  refine Relation.ReflTransGen.head (b := singleKeyTapscript pubkey)
    ⟨by decide, _, Interpreter.Token.read_of_lt (by decide) _⟩ ?_
  exact reflTransGen_passesToken_push32 hpubkey (by decide) (by decide)

/-- Tapscript execution of `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`, for a
32-byte key, on the one-element stack `[sig]` succeeds when the signature is
non-empty and at most 520 bytes, the validation weight is at least 50, and
the checker's Schnorr answer for the signature and key at code-separator
position 0 (the separator is opcode 0) is success. -/
theorem executeWitnessScript_codeSeparatorTapscript (flags : Flags)
    {checker : SignatureChecker} {validationWeight : Int} {pubkey sig : List UInt8}
    (hpubkey : pubkey.length = 32) (hsig : sig ≠ []) (hsize : sig.length ≤ 520)
    (hweight : 50 ≤ validationWeight) (hcheck : checker.checkSchnorr sig pubkey 0 = .ok ()) :
    executeWitnessScript flags .tapscript checker validationWeight
      (codeSeparatorTapscript pubkey) [sig] = .ok () := by
  have hscan := scan_codeSeparatorTapscript hpubkey
  have hsep : Token.read 0xab (singleKeyTapscript pubkey) =
      some (⟨0xab, []⟩, singleKeyTapscript pubkey) :=
    Interpreter.Token.read_of_lt (by decide) _
  have hread := read_push32 hpubkey [0xac]
  have hcs : Token.read 0xac [] = some (⟨0xac, []⟩, []) := Interpreter.Token.read_of_lt
    (by decide) []
  have hrun : eval flags .tapscript checker validationWeight (codeSeparatorTapscript pubkey)
      [sig] = .ok [[1]] := by
    simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
      ite_false, codeSeparatorTapscript]
    rw [Interpreter.run_cons_of_read _ hsep, Interpreter.step_tapscript_exec rfl rfl (by simp)
      rfl]
    simp only [show Opcode.ofByte 0xab = .codeSeparator from rfl, Interpreter.execute,
      ExecState.initial, decide_true, bind, Except.bind, Interpreter.checkStackSize,
      List.length_cons, List.length_nil]
    rw [ite_eq_right (by omega)]
    simp only [singleKeyTapscript]
    rw [Interpreter.run_cons_of_read _ hread, Interpreter.step_push (by simp)
      (by simp [hpubkey]) rfl (by simp)]
    simp only
    rw [Interpreter.run_cons_of_read _ hcs, Interpreter.step_tapscript_exec rfl rfl
      (by simp) rfl]
    simp only [show Opcode.ofByte 0xac = .checkSig false from rfl, Interpreter.execute,
      Interpreter.checkSig]
    rw [checkSignature_tapscript_codeSeparatorPosition rfl hpubkey]
    simp [hsig, show ¬ validationWeight - 50 < 0 by omega, Interpreter.codeSeparatorPosition,
      CodeSeparator.executed, hcheck, bind, Except.bind,
      Interpreter.checkStackSize, Interpreter.run_nil, Except.map, Interpreter.encodeBool]
  simp [executeWitnessScript, hscan, hsize, hrun, castToBool]

/-- In tapscript, the checker of a spend with annex `annex` and the tapleaf
hash of `script` accepts, at code-separator position `position`, a witness
element that the BIP341 hash-type rule splits into `hashType` and `sig`,
under the key `d⋅G`, when `sig` is the BIP340 signature with `d` of the
signature hash for `hashType` with that annex and the BIP342 extension of
that leaf at key version 0 and code-separator position `position`. -/
theorem signatureChecker_checkSchnorr_signWithNonce_codeSeparator (ctx : SpendContext)
    {annex : Option (List UInt8)} {script : List UInt8} {position : UInt32} {d k : Nat}
    {hashType : UInt8} {element sig : List UInt8} {sighash : Hash256}
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := position }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    (ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion script))).checkSchnorr
      element (serializeXOnly (smul d generator)) position = .ok () := by
  rw [SpendContext.signatureChecker_checkSchnorr]
  have hok : ctx.checkSchnorrSignature annex
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script,
              codeSeparatorPosition := position })
      element (serializeXOnly (smul d generator)) = .ok () :=
    (SpendContext.checkSchnorrSignature_eq_ok_iff _ _ _ _ _).mpr
      ⟨hashType, sig, sighash, hsplit, hsighash, Schnorr.verify_signWithNonce hsig⟩
  rw [hok]
  rfl

/-- Under WITNESS and TAPROOT, let `script` be the tapscript
`OP_CODESEPARATOR <d⋅G> OP_CHECKSIG` for a signing key `d`, and let the
internal secret key `d'` lie in `[1, n-1]`. Take a merkle path of at most
128 elements of 32 bytes each such that tweaking the x-only key of `d'⋅G`
towards the root computed from the script's tapscript leaf and the path
gives the output key `q` with parity `odd`. Spending `OP_1 <q>` with an
empty scriptSig and the witness `[element, script, controlBlock]`, where the
control block is built with `odd`, the internal key and the path, succeeds
when the BIP341 hash-type rule splits `element` into `hashType` and `sig`,
the signature hash for `hashType` with no annex and the leaf's BIP342
extension at key version 0 and code-separator position 0 is `sighash`, and
`sig` is the BIP340 signature of `sighash` with `d`. -/
theorem verifyScript_codeSeparatorTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' d k : Nat}
    {script : List UInt8} {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    {hashType : UInt8} {element sig : List UInt8} {sighash : Hash256}
    (hscript : script = codeSeparatorTapscript (serializeXOnly (smul d generator)))
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0 }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q)
      [element, script, Taproot.ControlBlock.build tapscriptLeafVersion odd
        (serializeXOnly (smul d' generator)) path] = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue]
  have h := verifyTaproot_scriptPath_build flags ctx (inputs := [element]) hpath hdepth htweak
  simp only [List.reverse_singleton, List.singleton_append] at h
  rw [h]
  have hsize := schnorrHashType_length hsplit
  have hcheck := signatureChecker_checkSchnorr_signWithNonce_codeSeparator ctx hsplit hsighash
    hsig
  subst hscript
  exact executeWitnessScript_codeSeparatorTapscript flags (serializeXOnly_length _)
    (by rintro rfl; simp at hsize) (by omega) (by omega) hcheck

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
(with parity `odd`) is the output key `tweakPubKey` gives for the internal
key `d'⋅G` (with `d'` in `[1, n-1]`) and the root computed from the
tapscript `script = OP_CODESEPARATOR <d⋅G> OP_CHECKSIG` and a merkle path
of at most 128 elements of 32 bytes each; the input's witness is
`[element, script, controlBlock]` with the control block built from `odd`,
the internal key and the path; the BIP341 hash-type rule splits `element`
into `hashType` and `sig`; the signature hash of the input for `hashType`,
over the coins' outputs, with no annex and the leaf's BIP342 extension at
key version 0 and code-separator position 0, is `sighash`; and `sig` is the
BIP340 signature of `sighash` with `d`. -/
theorem scriptCheck_codeSeparatorTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' d k : Nat} {script : List UInt8}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8} {hashType : UInt8}
    {element sig : List UInt8} {sighash : Hash256}
    (hscript : script = codeSeparatorTapscript (serializeXOnly (smul d generator)))
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = [element, script,
      Taproot.ControlBlock.build tapscriptLeafVersion odd (serializeXOnly (smul d' generator))
        path])
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0 }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_codeSeparatorTapscript hwitness htaproot ⟨coins.map Coin.output, i, tx⟩
      hscript hd0 hdn hpath hdepth htweak hsplit hsighash hsig]
  rfl

/-! ## Legacy and witness v0 -/

section Legacy

open Interpreter

/-- The legacy and witness v0 script `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`:
the opcode `0xab`, then the pay-to-pubkey script. A signature check in it
commits to the script code after the separator, the pay-to-pubkey script
`<pubkey> OP_CHECKSIG`. -/
def codeSeparatorPayToPubKeyScript (pubkey : List UInt8) : List UInt8 :=
  0xab :: (pushEncoding pubkey ++ [0xac])

/-- Under a legacy or witness v0 signature version,
`OP_CODESEPARATOR <pubkey> OP_CHECKSIG` for a key of at most 75 bytes, run on
the one-element stack `sig`, with a signature that passes the consensus
encoding rule, leaves the checker's ECDSA verdict on the signature, the key
and the script code after the separator, `<pubkey> OP_CHECKSIG` (under
`SigVersion.base` with every canonical push of the signature removed). -/
theorem eval_codeSeparatorPayToPubKeyScript {flags : Flags} {sigVersion : SigVersion}
    (hsv : sigVersion ≠ .tapscript) (checker : SignatureChecker)
    {pubkey sig : List UInt8} (hpk : pubkey.length ≤ 75)
    (henc : checkSignatureEncoding flags sig = .ok ()) :
    eval flags sigVersion checker 0 (codeSeparatorPayToPubKeyScript pubkey) [sig] =
      .ok [encodeBool (checker.checkEcdsa sig pubkey
        (ecdsaScriptCode sigVersion (pushEncoding pubkey ++ [0xac]) sig) sigVersion)] := by
  have hchecksig : Opcode.ofByte 0xac = .checkSig false := rfl
  have hsep : Token.read 0xab (pushEncoding pubkey ++ [0xac]) =
      some (⟨0xab, []⟩, pushEncoding pubkey ++ [0xac]) := Token.read_of_lt (by decide) _
  unfold codeSeparatorPayToPubKeyScript
  simp only [eval, evalState]
  rw [ite_eq_right (by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_append,
      pushEncoding_of_length_le hpk, List.length_nil] at h
    omega)]
  have hstep (ctx : Context) (hv : ctx.sigVersion = sigVersion) (n : Nat) :
      step ctx ⟨0xab, []⟩ n (ExecState.initial [sig] 0) =
        .ok { ExecState.initial [sig] 0 with
          opCount := 1, opcodePosition := 1,
          codeSeparator := some (CodeSeparator.executed n (UInt32.ofNat 0) false) } := by
    cases sigVersion <;>
      first
      | exact absurd rfl hsv
      | simp [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript, Opcode.isDisabled,
          show Opcode.ofByte 0xab = .codeSeparator from rfl, execute, bind, Except.bind,
          checkStackSize, ExecState.initial]
  rw [run_cons_of_read _ hsep, hstep _ rfl]
  dsimp only
  rw [run_pushEncoding_append hpk rfl (by simp [ExecState.initial]),
    run_opcode (by decide) (by decide)]
  cases sigVersion with
  | tapscript => exact absurd rfl hsv
  | base =>
    simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, hchecksig, Opcode.isDisabled,
      execute, checkSig, checkSignature, henc, bind, Except.bind, checkStackSize, run_nil,
      Except.map, scriptCode, CodeSeparator.executed, ecdsaScriptCode, ExecState.initial]
  | witnessV0 =>
    simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, hchecksig, Opcode.isDisabled,
      execute, checkSig, checkSignature, henc, bind, Except.bind, checkStackSize, run_nil,
      Except.map, scriptCode, CodeSeparator.executed, ecdsaScriptCode, ExecState.initial]

/-- Take the witness script `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`, whose
SHA-256 is true as a stack element, and a signature `EcdsaSigned` by
`pubkey` over the BIP143 signature hash of the input with the script code
after the separator, `<pubkey> OP_CHECKSIG`, and the input's spent amount.
Under every flag set, the empty scriptSig and the witness
`<sig> <witnessScript>` spend `OP_0 <SHA256(witnessScript)>`. -/
theorem verifyScript_payToWitnessScriptHashCodeSeparator (flags : Flags) (ctx : SpendContext)
    {pubkey sig : List UInt8}
    (htrue : castToBool (Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) = true)
    (hsigned : EcdsaSigned (fun hashType =>
      Sighash.witnessV0 (pushEncoding pubkey ++ [0xac]) ctx.amount ctx.tx ctx.index
        hashType.toUInt32) sig pubkey) :
    verifyScript flags ctx []
      ([0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey))
      [sig, codeSeparatorPayToPubKeyScript pubkey] = .ok () := by
  have hpk : pubkey.length ≤ 75 := by
    obtain ⟨_, _, _, _, _, _, _, hparse, _, _⟩ := hsigned
    rcases parseSec1_length hparse with h | h <;> omega
  have hsigLen := hsigned.length_le
  have hh := Sha256.sha256_length (codeSeparatorPayToPubKeyScript pubkey)
  have hspk : [0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey) =
      [[], Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)].flatMap pushEncoding := by
    simp [hh, pushEncoding]
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none) []
      ([0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) = .ok [] := by
    unfold verifyLegacyStacks
    rw [eval_nil]
    dsimp only
    rw [hspk, eval_pushes _ []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> simp [hh])
      (by simp) (by simp)]
    simp [htrue]
  have hprogram : witnessProgram?
      ([0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) =
        some (0, Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) := by
    simp [witnessProgram?, hh]
  have hp2sh : isPayToScriptHash
      ([0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) = false := by
    simp [isPayToScriptHash]
  have hcheck : (ctx.signatureChecker none none).checkEcdsa sig pubkey
      (pushEncoding pubkey ++ [0xac]) .witnessV0 = true :=
    hsigned.checkEcdsa ctx (scriptCode := pushEncoding pubkey ++ [0xac])
      (sigVersion := .witnessV0) (fun _ => rfl)
  have hscript : eval flags .witnessV0 (ctx.signatureChecker none none) 0
      (codeSeparatorPayToPubKeyScript pubkey) [sig] = .ok [[1]] := by
    rw [eval_codeSeparatorPayToPubKeyScript (by decide) _ hpk
      (hsigned.checkSignatureEncoding flags)]
    simp only [ecdsaScriptCode, reduceCtorEq, ite_false, hcheck]
    rfl
  have hsmall : ¬ ([sig].any fun element => decide (520 < element.length)) = true := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, not_lt]
    omega
  have hone : castToBool [1] = true := by decide
  have hwp : verifyWitnessProgram flags ctx [sig, codeSeparatorPayToPubKeyScript pubkey] 0
      (Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) false = .ok () := by
    simp only [verifyWitnessProgram, ↓reduceIte, hh, executeWitnessScript, reduceCtorEq,
      false_and, hsmall, hscript, hone, List.getLast?_cons_cons, List.getLast?_singleton,
      List.dropLast_cons_cons, List.dropLast_singleton, List.reverse_singleton]
  unfold verifyScript
  rw [hlegacy]
  simp only [List.cons_append, List.nil_append] at hprogram hp2sh
  cases hw : flags.witness
  · simp [bind, Except.bind, hp2sh]
  · simp [bind, Except.bind, hprogram, hp2sh, hwp, Except.map]

/-- `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`, for a key of at most 75 bytes,
is not a witness program: its first byte is not a version opcode. -/
theorem witnessProgram?_codeSeparatorPayToPubKeyScript {pubkey : List UInt8}
    (hpk : pubkey.length ≤ 75) :
    witnessProgram? (codeSeparatorPayToPubKeyScript pubkey) = none := by
  simp [codeSeparatorPayToPubKeyScript, pushEncoding_of_length_le hpk, witnessProgram?]

/-- `OP_CODESEPARATOR <pubkey> OP_CHECKSIG` is not P2SH. -/
theorem isPayToScriptHash_codeSeparatorPayToPubKeyScript (pubkey : List UInt8) :
    isPayToScriptHash (codeSeparatorPayToPubKeyScript pubkey) = false := by
  simp [codeSeparatorPayToPubKeyScript, isPayToScriptHash]

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, take the bare scriptPubKey `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`
and the signature `sig = Der.encode r s ++ [hashType]`, where `(r, s)` is
`Ecdsa.sign d k` of the legacy signature hash of the input for `hashType`
with the script code after the separator, `<pubkey> OP_CHECKSIG`. Under
every flag set, the scriptSig that pushes `sig` spends the scriptPubKey,
provided the witness is empty when WITNESS is set. -/
theorem verifyScript_codeSeparatorPayToPubKey (flags : Flags) (ctx : SpendContext)
    {d k r s : Nat} {hashType : UInt8} {pubkey : List UInt8} {witness : List (List UInt8)}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy (pushEncoding pubkey ++ [0xac]) ctx.tx
      ctx.index hashType.toUInt32).bytes) = some (r, s))
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx (pushEncoding (Der.encode r s ++ [hashType]))
      (codeSeparatorPayToPubKeyScript pubkey) witness = .ok () := by
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  have hsigLen := encode_append_length_le hrn hsn hashType
  have hpkLen' := parseSec1_length hpk
  have hpkLen : pubkey.length ≤ 75 := by omega
  rw [verifyScript_eq_verifyLegacy flags ctx
    (witnessProgram?_codeSeparatorPayToPubKeyScript hpkLen)
    (isPayToScriptHash_codeSeparatorPayToPubKeyScript pubkey) hwitness]
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (pushEncoding (Der.encode r s ++ [hashType])) [] = .ok [Der.encode r s ++ [hashType]] := by
    have := eval_pushes (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0)
      [Der.encode r s ++ [hashType]] []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
      (by simp) (by simp)
    simpa using this
  have hcheck : (ctx.signatureChecker none none).checkEcdsa (Der.encode r s ++ [hashType]) pubkey
      (ecdsaScriptCode .base (pushEncoding pubkey ++ [0xac]) (Der.encode r s ++ [hashType]))
      .base = true := by
    have hne : Der.encode r s ++ [hashType] ≠ pubkey := encode_append_ne_of_parseSec1 hpk
    simp only [ecdsaScriptCode, ite_true, findAndDelete_payToPubKeyScript hpkLen (by omega) hne]
    exact ctx.checkEcdsa_encode_sign (sigVersion := .base) hk0 hkn hpk rfl hsign
  rw [verifyLegacy_eq_ok_iff]
  refine ⟨_, [1], [], hsig, ?_, rfl⟩
  rw [eval_codeSeparatorPayToPubKeyScript (by decide) _ hpkLen
    (checkSignatureEncoding_encode flags hrn hsn hashType), hcheck]
  rfl

/-- Input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when, for the witness script
`OP_CODESEPARATOR <pubkey> OP_CHECKSIG` whose SHA-256 is true as a stack
element: the coin's scriptPubKey is `OP_0 <SHA256(witnessScript)>`; the
input's scriptSig is empty; its witness is `<sig> <witnessScript>`; and
`sig` is `EcdsaSigned` by `pubkey` over the BIP143 signature hash of the
input with the script code `<pubkey> OP_CHECKSIG` and the coin's value as
amount. -/
theorem scriptCheck_payToWitnessScriptHashCodeSeparator (flags : Flags) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {pubkey sig : List UInt8}
    (htrue : castToBool (Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey)) = true)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0x00, 0x20] ++ Sha256.sha256 (codeSeparatorPayToPubKeyScript pubkey))
    (hscriptSig : input.scriptSig.code.val = [])
    (hwitness : tx.inputWitness i = [sig, codeSeparatorPayToPubKeyScript pubkey])
    (hsigned : EcdsaSigned (fun hashType =>
      Sighash.witnessV0 (pushEncoding pubkey ++ [0xac]) coin.output.value tx i
        hashType.toUInt32) sig pubkey) :
    scriptCheck flags coins i tx = true := by
  have hamount : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount =
      coin.output.value := by
    simp [SpendContext.amount, hcoin]
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitness,
    verifyScript_payToWitnessScriptHashCodeSeparator flags ⟨coins.map Coin.output, i, tx⟩
      htrue (by rw [hamount]; exact hsigned)]
  rfl

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when: the coin's scriptPubKey is
`OP_CODESEPARATOR <pubkey> OP_CHECKSIG`; the input's scriptSig is the push
of `sig = Der.encode r s ++ [hashType]`, where `(r, s)` is `Ecdsa.sign d k`
of the legacy signature hash of the input for `hashType` with the script
code `<pubkey> OP_CHECKSIG`; and the input's witness is empty when WITNESS
is set. -/
theorem scriptCheck_codeSeparatorPayToPubKey (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    {pubkey : List UInt8} (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = codeSeparatorPayToPubKeyScript pubkey)
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy (pushEncoding pubkey ++ [0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey,
    verifyScript_codeSeparatorPayToPubKey flags ⟨coins.map Coin.output, i, tx⟩ hk0 hkn hpk hsign
      hwitness]
  rfl

end Legacy

end BtcLean.Script
