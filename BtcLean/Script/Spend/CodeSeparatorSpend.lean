import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # Completeness of a tapscript spend that executes `OP_CODESEPARATOR`

  The sign-then-spend theorems of `ScriptPathSpend.lean` cover leaves that
  execute no `OP_CODESEPARATOR`, whose signatures commit to the
  code-separator position `0xFFFFFFFF`. BIP342 makes a signature commit to
  the opcode position of the last executed `OP_CODESEPARATOR` instead. This
  module proves one such leaf complete: the single-key tapscript
  `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`. The separator is opcode 0, so
  the interpreter records position 0 and the signer signs the BIP341
  signature hash with the BIP342 extension at code-separator position 0.

  The legacy and witness v0 analogue, where the script code a signature
  commits to is the script after the separator, is not proved here. Its
  proof needs the same three steps as this one (run the separator, push
  the key, check the signature) composed with the ECDSA signing
  completeness of `EcdsaScripts.lean` over the shortened script code, and
  for legacy scripts the FindAndDelete side condition on that code. It is
  recorded as a follow-up on issue #39.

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

end BtcLean.Script
