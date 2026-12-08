import BtcLean.Script.Spend.KeyPathSpend
import BtcLean.Script.Taproot.ControlBlockBuild

/-!
  # Completeness of the Taproot script-path spend

  `scriptCheck_keyPath_tweakSecKey` (`KeyPathSpend.lean`) shows that an
  honest key-path spend passes `scriptCheck`. This module does the same for
  the script path (BIP341 "Script validation rules", BIP342): an input that
  reveals a tapscript leaf, a control block built for it, and a signature
  made with the leaf's key passes `scriptCheck`, the per-input judgment that
  `connectBlockScriptsRule` applies.

  The spend goes through three layers, and each BIP342 condition is either
  proved here or stated as a hypothesis.

  * The commitment. `Taproot.ControlBlock.verifyScriptPath_build` shows the
    built control block passes the commitment check. Its first byte is
    `0xc0` or `0xc1`, never the annex tag `0x50`, so the witness has no
    annex (`annex?_build_eq_none`), and the leaf version is tapscript's, so
    the leaf runs as tapscript (`verifyTaproot_scriptPath_build`).
  * The script. For `<pubkey> OP_CHECKSIG` with a 32-byte key:
    - the `OP_SUCCESSx` pre-scan reads the whole script and finds none
      (`scan_singleKeyTapscript`);
    - the initial stack is one element, so the 1,000-element limit holds;
    - a signature the hash-type rule accepts is 64 or 65 bytes, under the
      520-byte element limit (`schnorrHashType_length`);
    - the initial validation weight is the witness's serialized size plus
      50, so it is at least 50, which pays for the one signature;
    - the script has no `OP_IF`, so tapscript's MINIMALIF rule never
      applies;
    - `OP_CHECKSIG` leaves exactly the true element `[0x01]`, which passes
      the implicit clean-stack and truth checks.
  * The signature. In tapscript the checker verifies the Schnorr signature
    on the BIP341 signature hash with the BIP342 extension: the tapleaf
    hash, key version 0, and code-separator position `0xFFFFFFFF`, because
    the script executes no `OP_CODESEPARATOR`.

  The `k`-of-`n` threshold tapscript
  `<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD <k>
  OP_NUMEQUAL` is handled in general: any number `n` of 32-byte keys up to
  999, any threshold `k` from 1 to 16 (pushed as `OP_k`), and any choice of
  which keys sign, each signature under its own secret key and hash type,
  with the other elements empty. The bounds are the script's own: 999 keys
  is the most whose signatures, with the pushed key, fit under the
  1,000-element stack limit, and `OP_1 … OP_16` are the one-byte pushes of
  the threshold. Exactly `k` signatures must be present, because
  `OP_NUMEQUAL` compares the count with `k`. The validation weight is
  proved sufficient: every present signature is at least 64 bytes of the
  witness, and each costs 50.

  Checked claims:
  * `annex?_build_eq_none`: a witness ending in a control block built for
    the tapscript leaf version has no annex.
  * `verifyTaproot_scriptPath_build`: the Taproot spend of a witness made of
    a script's initial stack, the script and the control block built for it
    is the tapscript execution of the script on that stack, with no annex,
    the leaf's tapleaf hash, and the initial validation weight of the
    witness's serialized size plus 50.
  * `scan_singleKeyTapscript`: the `OP_SUCCESSx` pre-scan of
    `<pubkey> OP_CHECKSIG` finds no success opcode.
  * `executeWitnessScript_singleKeyTapscript`: tapscript execution of
    `<pubkey> OP_CHECKSIG` on a non-empty signature of at most 520 bytes,
    with a validation weight of at least 50, succeeds when the checker's
    Schnorr answer is success.
  * `signatureChecker_checkSchnorr_signWithNonce_codeSeparator`: the
    tapscript checker accepts a BIP340 signature made with `d` over the
    leaf's signature hash at a code-separator position, with or without an
    annex, under the key `d⋅G`.
  * `signatureChecker_checkSchnorr_signWithNonce`: the tapscript checker
    accepts a BIP340 signature made with `d` over the leaf's signature hash
    under the key `d⋅G`.
  * `verifyScript_singleKeyTapscript`, `scriptCheck_singleKeyTapscript`: a
    single-key script-path spend signed with the leaf's key passes
    `verifyScript` and `scriptCheck`.
  * `scriptCheck_singleKeyTapscript_default`,
    `scriptCheck_singleKeyTapscript_explicit`: the 64-byte form (the
    signature alone, SIGHASH_DEFAULT) and the 65-byte form (the signature
    followed by a non-zero hash-type byte) pass.
  * `run_checkSigChunk`, `run_checkSigAddChunk`, `run_checkSigAddChain`,
    `run_numEqualThreshold`: the steps of the threshold tapscript, each
    leaving the running count of non-empty signatures on the stack and
    spending 50 validation weight per signature.
  * `scan_thresholdTapscript`: the `OP_SUCCESSx` pre-scan of the threshold
    tapscript finds no success opcode.
  * `executeWitnessScript_thresholdTapscript`: tapscript execution of the
    threshold tapscript succeeds when exactly `k` signatures are present,
    each accepted by the checker, and the validation weight is at least
    `50 * k`.
  * `sum_length_le_witnessSerializedSize`, `countP_mul_le_sum_length`: the
    witness's serialized size is at least 64 bytes per present signature.
  * `verifyScript_thresholdTapscript`, `scriptCheck_thresholdTapscript`: a
    threshold script-path spend with exactly `k` signatures, each made with
    its key's secret over the leaf's signature hash, passes `verifyScript`
    and `scriptCheck`.
-/

namespace BtcLean.Script

open Secp256k1 Secp256k1.Point

/-! ## The witness layer -/

/-- The first byte of a tapscript control block is `0xc0` or `0xc1`, never
the annex tag `0x50`. -/
theorem tapscript_firstByte_ne_annexTag (odd : Bool) :
    (tapscriptLeafVersion ||| if odd then 1 else 0) ≠ Taproot.annexTag := by
  cases odd <;> decide

/-- A witness whose last element is a control block built for the tapscript
leaf version has no annex. -/
theorem annex?_build_eq_none (rest : List (List UInt8)) (odd : Bool)
    (internalKey : List UInt8) (path : List (List UInt8)) :
    Taproot.annex?
      (rest ++ [Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path]) =
        none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro a h
  obtain ⟨-, hlast, hhead⟩ := (Taproot.annex?_eq_some_iff _ a).mp h
  rw [List.getLast?_concat, Option.some.injEq] at hlast
  subst hlast
  simp only [Taproot.ControlBlock.build, List.head?_cons, Option.some.injEq] at hhead
  exact tapscript_firstByte_ne_annexTag odd hhead

/-- With TAPROOT handled by the caller, take a merkle path of at most 128
elements of 32 bytes each, and an internal key that `tweakPubKey` turns into
the output key `q` with parity `odd` for the root computed from the
tapscript leaf `script` and that path. Then the Taproot spend whose witness
is the script's initial stack `inputs` (top first, so the witness holds it
reversed), the script, and the control block built with `odd`, the internal
key and the path, is exactly the tapscript execution of `script` on
`inputs`, with no annex, the leaf's tapleaf hash, and the initial
validation weight of the whole witness's serialized size plus 50. -/
theorem verifyTaproot_scriptPath_build (flags : Flags) (ctx : SpendContext) {odd : Bool}
    {internalKey script q : List UInt8} {path inputs : List (List UInt8)}
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey internalKey
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q)) :
    verifyTaproot flags ctx
        (inputs.reverse ++
          [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path]) q =
      executeWitnessScript flags .tapscript
        (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script)))
        (witnessSerializedSize (inputs.reverse ++
          [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path]) + 50)
        script inputs := by
  have hkey : internalKey.length = 32 := by
    by_contra h
    rw [Taproot.tweakPubKey_eq_none_of_length_ne _ h] at htweak
    cases htweak
  have hannex := annex?_build_eq_none (inputs.reverse ++ [script]) odd internalKey path
  rw [List.append_assoc, List.singleton_append] at hannex
  have hparse := Taproot.ControlBlock.parse_build odd (leafVersion := tapscriptLeafVersion)
    (by decide) hkey hpath hdepth
  have hcommit := Taproot.ControlBlock.verifyScriptPath_build (by decide) hpath hdepth htweak
  simp only [verifyTaproot, Taproot.stripAnnex, hannex, Option.isSome_none, Bool.false_eq_true,
    ite_false, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_reverse, List.cons_append, hparse, hcommit, Bool.not_true, ite_true]

/-! ## The single-key tapscript -/

/-- The single-key tapscript `<pubkey> OP_CHECKSIG`: the opcode `0x20`
pushing the 32-byte x-only key, then `OP_CHECKSIG` (`0xac`). -/
def singleKeyTapscript (pubkey : List UInt8) : List UInt8 :=
  0x20 :: (pubkey ++ [0xac])

/-- A 32-byte direct push reads as one token holding the 32 bytes, leaving
whatever follows them. -/
theorem read_push32 {pubkey : List UInt8} (hpubkey : pubkey.length = 32) (rest : List UInt8) :
    Token.read 0x20 (pubkey ++ rest) = some (⟨0x20, pubkey⟩, rest) := by
  have h := Interpreter.Token.read_append (extra := rest) (read_directPush (data := pubkey)
    (by omega))
  have h20 : UInt8.ofNat pubkey.length = 0x20 := by rw [hpubkey]; rfl
  rw [h20] at h
  simpa using h

/-- The BIP342 `OP_SUCCESSx` pre-scan of `<pubkey> OP_CHECKSIG`, for a
32-byte key, reads the whole script and finds no success opcode. -/
theorem scan_singleKeyTapscript {pubkey : List UInt8} (hpubkey : pubkey.length = 32) :
    OpSuccessScan.scan (singleKeyTapscript pubkey) = .exhausted := by
  rw [OpSuccessScan.scan_eq_iff]
  refine ⟨[], ?_, trivial⟩
  refine Relation.ReflTransGen.head (b := [0xac]) ⟨by decide, _, read_push32 hpubkey [0xac]⟩ ?_
  exact Relation.ReflTransGen.single ⟨by decide, _, rfl⟩

/-- Tapscript execution of `<pubkey> OP_CHECKSIG`, for a 32-byte key, on the
one-element stack `[sig]` succeeds when the signature is non-empty and at
most 520 bytes, the validation weight is at least 50, and the checker's
Schnorr answer for the signature and key at code-separator position
`0xFFFFFFFF` is success. -/
theorem executeWitnessScript_singleKeyTapscript (flags : Flags) {checker : SignatureChecker}
    {validationWeight : Int} {pubkey sig : List UInt8} (hpubkey : pubkey.length = 32)
    (hsig : sig ≠ []) (hsize : sig.length ≤ 520) (hweight : 50 ≤ validationWeight)
    (hcheck : checker.checkSchnorr sig pubkey 0xFFFFFFFF = .ok ()) :
    executeWitnessScript flags .tapscript checker validationWeight (singleKeyTapscript pubkey)
      [sig] = .ok () := by
  have hscan := scan_singleKeyTapscript hpubkey
  have hread := read_push32 hpubkey [0xac]
  have hcs : Token.read 0xac [] = some (⟨0xac, []⟩, []) := Interpreter.Token.read_of_lt
    (by decide) []
  have hrun : eval flags .tapscript checker validationWeight (singleKeyTapscript pubkey) [sig] =
      .ok [[1]] := by
    simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
      ite_false, singleKeyTapscript]
    rw [Interpreter.run_cons_of_read _ hread, Interpreter.step_push (by simp)
      (by simp [hpubkey]) rfl (by simp [ExecState.initial])]
    simp only
    rw [Interpreter.run_cons_of_read _ hcs, Interpreter.step_tapscript_exec rfl rfl
      (by simp) rfl]
    simp only [show Opcode.ofByte 0xac = .checkSig false from rfl, Interpreter.execute,
      Interpreter.checkSig, ExecState.initial]
    rw [Interpreter.checkSignature_tapscript rfl (by rfl) hpubkey]
    simp [hsig, show ¬ validationWeight - 50 < 0 by omega, hcheck, bind, Except.bind,
      Interpreter.checkStackSize, Interpreter.run_nil, Except.map, Interpreter.encodeBool]
  simp [executeWitnessScript, hscan, hsize, hrun, castToBool]

/-! ## Signing the single-key leaf -/

/-- The x-only encoding of every point is 32 bytes. -/
theorem serializeXOnly_length (P : Point) : (serializeXOnly P).length = 32 := by
  cases P <;> exact bytesOfNat_length _ _

/-- A witness element that the BIP341 hash-type rule accepts is 64 or 65
bytes long. -/
theorem schnorrHashType_length {element body : List UInt8} {hashType : UInt8}
    (h : SpendContext.schnorrHashType element = some (hashType, body)) :
    element.length = 64 ∨ element.length = 65 := by
  unfold SpendContext.schnorrHashType at h
  split_ifs at h with h64 h65
  · exact Or.inl h64
  · exact Or.inr h65.1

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

/-- In tapscript, the checker of a spend with no annex and the tapleaf hash
of `script` accepts, at code-separator position `0xFFFFFFFF`, a witness
element that the BIP341 hash-type rule splits into `hashType` and `sig`,
under the key `d⋅G`, when `sig` is the BIP340 signature with `d` of the
signature hash for `hashType` with the BIP342 extension of that leaf (key
version 0, code-separator position `0xFFFFFFFF`) and no annex. -/
theorem signatureChecker_checkSchnorr_signWithNonce (ctx : SpendContext) {script : List UInt8}
    {d k : Nat} {hashType : UInt8} {element sig : List UInt8} {sighash : Hash256}
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script))).checkSchnorr
      element (serializeXOnly (smul d generator)) 0xFFFFFFFF = .ok () :=
  signatureChecker_checkSchnorr_signWithNonce_codeSeparator ctx hsplit hsighash hsig

/-- Under WITNESS and TAPROOT, let `script` be the single-key tapscript
`<d⋅G> OP_CHECKSIG` for a signing key `d`, and let the internal secret key
`d'` lie in `[1, n-1]`. Take a merkle path of at most 128 elements of 32
bytes each such that tweaking the x-only key of `d'⋅G` towards the root
computed from the script's tapscript leaf and the path gives the output key
`q` with parity `odd`. Spending `OP_1 <q>` with an empty scriptSig and the
witness `[element, script, controlBlock]`, where the control block is built
with `odd`, the internal key and the path, succeeds when the BIP341
hash-type rule splits `element` into `hashType` and `sig`, the signature hash
for `hashType` with no annex and the leaf's BIP342 extension (key version 0,
code-separator position `0xFFFFFFFF`) is `sighash`, and `sig` is the BIP340
signature of `sighash` with `d`. -/
theorem verifyScript_singleKeyTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' d k : Nat}
    {script : List UInt8} {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    {hashType : UInt8} {element sig : List UInt8} {sighash : Hash256}
    (hscript : script = singleKeyTapscript (serializeXOnly (smul d generator)))
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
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
  have hcheck := signatureChecker_checkSchnorr_signWithNonce ctx hsplit hsighash hsig
  subst hscript
  exact executeWitnessScript_singleKeyTapscript flags (serializeXOnly_length _)
    (by rintro rfl; simp at hsize) (by omega) (by omega) hcheck

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
(with parity `odd`) is the output key `tweakPubKey` gives for the internal
key `d'⋅G` (with `d'` in `[1, n-1]`) and the root computed from the
single-key tapscript `script = <d⋅G> OP_CHECKSIG` and a merkle path of at
most 128 elements of 32 bytes each; the input's witness is
`[element, script, controlBlock]` with the control block built from `odd`,
the internal key and the path; the BIP341 hash-type rule splits `element`
into `hashType` and `sig`; the signature hash of the input for `hashType`,
over the coins' outputs, with no annex and the leaf's BIP342 extension (key
version 0, code-separator position `0xFFFFFFFF`), is `sighash`; and `sig` is
the BIP340 signature of `sighash` with `d`. -/
theorem scriptCheck_singleKeyTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' d k : Nat} {script : List UInt8}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8} {hashType : UInt8}
    {element sig : List UInt8} {sighash : Hash256}
    (hscript : script = singleKeyTapscript (serializeXOnly (smul d generator)))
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
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_singleKeyTapscript hwitness htaproot ⟨coins.map Coin.output, i, tx⟩ hscript
      hd0 hdn hpath hdepth htweak hsplit hsighash hsig]
  rfl

/-- The 64-byte form: with the first witness element being the BIP340
signature with `d` of the SIGHASH_DEFAULT (hash type `0x00`) tapscript
signature hash, the single-key script-path spend passes `scriptCheck`. -/
theorem scriptCheck_singleKeyTapscript_default {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {d' d k : Nat} {script : List UInt8}
    {path : List (List UInt8)} {odd : Bool} {q sig : List UInt8} {sighash : Hash256}
    (hscript : script = singleKeyTapscript (serializeXOnly (smul d generator)))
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
    (hwitnessStack : tx.inputWitness i = [sig, script,
      Taproot.ControlBlock.build tapscriptLeafVersion odd (serializeXOnly (smul d' generator))
        path])
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i 0 none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_singleKeyTapscript hwitness htaproot hscript hd0 hdn hpath hdepth htweak hlen
    hinput hscriptSig hcoin hscriptPubKey hwitnessStack
    (by simp [SpendContext.schnorrHashType, signWithNonce_length hsig]) hsighash hsig

/-- The 65-byte form: with the first witness element being the BIP340
signature with `d` of the tapscript signature hash for a non-zero hash type
`hashType`, followed by the byte `hashType`, the single-key script-path
spend passes `scriptCheck`. -/
theorem scriptCheck_singleKeyTapscript_explicit {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {d' d k : Nat} {script : List UInt8}
    {path : List (List UInt8)} {odd : Bool} {q sig : List UInt8} {hashType : UInt8}
    {sighash : Hash256}
    (hscript : script = singleKeyTapscript (serializeXOnly (smul d generator)))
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
    (hwitnessStack : tx.inputWitness i = [sig ++ [hashType], script,
      Taproot.ControlBlock.build tapscriptLeafVersion odd (serializeXOnly (smul d' generator))
        path])
    (hhashType : hashType ≠ 0)
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_singleKeyTapscript hwitness htaproot hscript hd0 hdn hpath hdepth htweak hlen
    hinput hscriptSig hcoin hscriptPubKey hwitnessStack
    (by simp [SpendContext.schnorrHashType, signWithNonce_length hsig, hhashType]) hsighash hsig

/-! ## The threshold tapscript -/

/-- One `<pubkey> OP_CHECKSIGADD` step of a threshold tapscript: the opcode
`0x20` pushing the 32-byte x-only key, then `OP_CHECKSIGADD` (`0xba`). -/
def checkSigAddChunk (pubkey : List UInt8) : List UInt8 :=
  0x20 :: (pubkey ++ [0xba])

/-- The `k`-of-`n` threshold tapscript
`<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD <k> OP_NUMEQUAL`
for the first key `first`, the other keys `others` in order, and a threshold
`k` from 1 to 16, pushed as the opcode `OP_k` (`0x50 + k`). -/
def thresholdTapscript (first : List UInt8) (others : List (List UInt8)) (threshold : Nat) :
    List UInt8 :=
  singleKeyTapscript first ++ (others.map checkSigAddChunk).flatten ++
    [UInt8.ofNat (0x50 + threshold), 0x9c]

/-- A number below `2 ^ 31` as a natural reads back from its minimal
encoding as a four-byte operand. -/
theorem readNumber_encode_nat {c : Nat} (h : c < 2 ^ 31) :
    Interpreter.readNumber (ScriptNum.encode c) = .ok c :=
  Interpreter.readNumber_encode (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h)

/-- In an executing tapscript branch with no executed `OP_CODESEPARATOR`
and an empty altstack, one `<pubkey> OP_CHECKSIGADD` step, for a 32-byte
key, on a stack holding the count `c` (below `2 ^ 31 - 1`) above a signature
`sig` and fewer than 1,000 elements, leaves the count plus one if `sig` is
non-empty (and plus zero if it is empty) above the rest, and spends 50
validation weight for a non-empty signature, when the signature is empty or
the checker's Schnorr answer for it is success and the budget covers it. -/
theorem run_checkSigAddChunk {ctx : Context} (hv : ctx.sigVersion = .tapscript)
    {pubkey sig : List UInt8} {c : Nat} {rest : List (List UInt8)} {s : ExecState}
    (after : List UInt8) (hpubkey : pubkey.length = 32)
    (hsig : sig = [] ∨ ctx.checker.checkSchnorr sig pubkey 0xFFFFFFFF = .ok ())
    (hstack : s.stack = ScriptNum.encode c :: sig :: rest)
    (hcond : s.conditions = []) (halt : s.altStack = []) (hcs : s.codeSeparator = none)
    (hroom : s.stack.length < 1000) (hc : c + 1 < 2 ^ 31)
    (hweight : (if sig = [] then 0 else 50) ≤ s.validationWeight) :
    ∃ s', Interpreter.run ctx (checkSigAddChunk pubkey ++ after) s =
        Interpreter.run ctx after s' ∧
      s'.stack = ScriptNum.encode ((c + if sig = [] then 0 else 1 : Nat) : Int) :: rest ∧
      s'.conditions = [] ∧ s'.altStack = [] ∧ s'.codeSeparator = none ∧
      s'.validationWeight = s.validationWeight - (if sig = [] then 0 else 50) := by
  have hread := read_push32 hpubkey (0xba :: after)
  have hop : Token.read 0xba after = some (⟨0xba, []⟩, after) :=
    Interpreter.Token.read_of_lt (by decide) after
  have hbytes : checkSigAddChunk pubkey ++ after = 0x20 :: (pubkey ++ 0xba :: after) := by
    simp [checkSigAddChunk]
  rw [hbytes, Interpreter.run_cons_of_read _ hread, Interpreter.step_push (by simp)
    (by simp [hpubkey]) (by simp [hcond]) (by simp [halt]; omega)]
  simp only
  rw [Interpreter.run_cons_of_read _ hop, Interpreter.step_tapscript_exec hv (by simp [hcond])
    (by simp) rfl]
  simp only [show Opcode.ofByte 0xba = .checkSigAdd from rfl, Interpreter.execute,
    Interpreter.checkSigAdd, hv, ne_eq, not_true_eq_false, ite_false, hstack]
  rw [readNumber_encode_nat (by omega)]
  simp only [bind, Except.bind]
  rw [Interpreter.checkSignature_tapscript hv (by simpa using hcs) hpubkey]
  have hlen : rest.length + 2 < 1000 := by simpa [hstack] using hroom
  by_cases hs : sig = []
  · subst hs
    simp only [ite_true, Bool.false_eq_true, ite_false, Interpreter.checkStackSize,
      List.length_cons, halt, List.length_nil, Int.add_zero, Nat.add_zero, Int.sub_zero]
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl, rfl, hcond, rfl, hcs, rfl⟩
  · have hok := hsig.resolve_left hs
    simp only [hs, ite_false] at hweight ⊢
    simp only [show ¬ s.validationWeight - 50 < 0 by omega, ite_false, hok, ite_true,
      Interpreter.checkStackSize, List.length_cons, halt, List.length_nil]
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl, by push_cast; rfl, hcond, rfl, hcs, rfl⟩

/-- In an executing tapscript branch with no executed `OP_CODESEPARATOR`
and an empty altstack, the `OP_CHECKSIGADD` steps for a list of 32-byte keys,
each paired with the signature beneath it, on a stack holding the count `c`
above those signatures (in key order) and fewer than 1,000 elements, leave
`c` plus the number of non-empty signatures above the rest, and spend 50
validation weight per non-empty signature, when every signature is empty
or the checker's Schnorr answer for it is success, the budget covers every
non-empty signature, and the counts stay below `2 ^ 31`. -/
theorem run_checkSigAddChain {ctx : Context} (hv : ctx.sigVersion = .tapscript)
    (after : List UInt8) :
    ∀ (pairs : List (List UInt8 × List UInt8)) (c : Nat) (rest : List (List UInt8))
      (s : ExecState),
      (∀ p ∈ pairs, p.1.length = 32) →
      (∀ p ∈ pairs, p.2 = [] ∨ ctx.checker.checkSchnorr p.2 p.1 0xFFFFFFFF = .ok ()) →
      s.stack = ScriptNum.encode c :: (pairs.map Prod.snd ++ rest) →
      s.conditions = [] → s.altStack = [] → s.codeSeparator = none →
      s.stack.length < 1000 → c + pairs.length < 2 ^ 31 →
      50 * (pairs.countP fun p => !p.2.isEmpty) ≤ s.validationWeight →
      ∃ s', Interpreter.run ctx ((pairs.map fun p => checkSigAddChunk p.1).flatten ++ after) s =
          Interpreter.run ctx after s' ∧
        s'.stack = ScriptNum.encode ((c + pairs.countP fun p => !p.2.isEmpty : Nat) : Int) ::
          rest ∧
        s'.conditions = [] ∧ s'.altStack = [] ∧ s'.codeSeparator = none ∧
        s'.validationWeight = s.validationWeight - 50 * (pairs.countP fun p => !p.2.isEmpty)
  | [], c, rest, s, _, _, hstack, hcond, halt, hcs, _, _, _ =>
    ⟨s, rfl, by simpa using hstack, hcond, halt, hcs, by simp⟩
  | (pubkey, sig) :: pairs, c, rest, s, hkeys, hsigs, hstack, hcond, halt, hcs, hroom, hc,
      hweight => by
    have hb : (if sig = [] then 0 else 1) = (if (!sig.isEmpty) = true then 1 else 0) := by
      cases sig <;> simp
    have hb50 : (if sig = [] then (0 : Int) else 50) =
        50 * ((if (!sig.isEmpty) = true then 1 else 0 : Nat) : Int) := by
      cases sig <;> simp
    simp only [List.countP_cons, Nat.cast_add, mul_add] at hweight ⊢
    have hcount0 : (0 : Int) ≤ 50 * ((pairs.countP fun p => !p.2.isEmpty : Nat) : Int) := by
      positivity
    have hcount1 : (0 : Int) ≤ 50 * ((if (!sig.isEmpty) = true then 1 else 0 : Nat) : Int) := by
      positivity
    obtain ⟨s₁, hrun₁, hstack₁, hcond₁, halt₁, hcs₁, hweight₁⟩ :=
      run_checkSigAddChunk hv ((pairs.map fun p => checkSigAddChunk p.1).flatten ++ after)
        (hkeys _ List.mem_cons_self) (hsigs _ List.mem_cons_self)
        (rest := pairs.map Prod.snd ++ rest) (by simpa using hstack) hcond halt hcs hroom
        (by simp at hc; omega) (by rw [hb50]; omega)
    have hroom₁ : s₁.stack.length < 1000 := by
      rw [hstack] at hroom
      rw [hstack₁]
      simp only [List.length_cons, List.length_append, List.length_map, List.map_cons,
        List.cons_append] at hroom ⊢
      omega
    obtain ⟨s₂, hrun₂, hstack₂, hcond₂, halt₂, hcs₂, hweight₂⟩ :=
      run_checkSigAddChain hv after pairs _ rest s₁
        (fun p hp => hkeys p (List.mem_cons_of_mem _ hp))
        (fun p hp => hsigs p (List.mem_cons_of_mem _ hp)) hstack₁ hcond₁ halt₁ hcs₁ hroom₁
        (by simp at hc; split <;> omega) (by rw [hweight₁, hb50]; omega)
    refine ⟨s₂, ?_, ?_, hcond₂, halt₂, hcs₂, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [hrun₁, hrun₂]
    · rw [hstack₂, hb]
      congr 2
      omega
    · rw [hweight₂, hweight₁, hb50]
      rw [sub_sub, add_comm]

/-- `encodeBool` is the minimal encoding of the number 1 for true and 0 for
false. -/
theorem encodeBool_eq_encode (b : Bool) :
    Interpreter.encodeBool b = ScriptNum.encode ((if b then 1 else 0 : Nat) : Int) := by
  have he : ScriptNum.encode 1 = [1] := by decide +kernel
  cases b <;> simp [Interpreter.encodeBool, he]

/-- In an executing tapscript branch with no executed `OP_CODESEPARATOR`
and an empty altstack, the step `<pubkey> OP_CHECKSIG`, for a 32-byte key, on
a stack holding a signature `sig` on top and fewer than 1,000 elements,
replaces `sig` by the count 1 if it is non-empty (and 0 if it is empty), and
spends 50 validation weight for a non-empty signature, when the signature is
empty or the checker's Schnorr answer for it is success and the budget
covers it. -/
theorem run_checkSigChunk {ctx : Context} (hv : ctx.sigVersion = .tapscript)
    {pubkey sig : List UInt8} {rest : List (List UInt8)} {s : ExecState}
    (after : List UInt8) (hpubkey : pubkey.length = 32)
    (hsig : sig = [] ∨ ctx.checker.checkSchnorr sig pubkey 0xFFFFFFFF = .ok ())
    (hstack : s.stack = sig :: rest)
    (hcond : s.conditions = []) (halt : s.altStack = []) (hcs : s.codeSeparator = none)
    (hroom : s.stack.length < 1000)
    (hweight : (if sig = [] then 0 else 50) ≤ s.validationWeight) :
    ∃ s', Interpreter.run ctx (singleKeyTapscript pubkey ++ after) s =
        Interpreter.run ctx after s' ∧
      s'.stack = ScriptNum.encode ((if sig = [] then 0 else 1 : Nat) : Int) :: rest ∧
      s'.conditions = [] ∧ s'.altStack = [] ∧ s'.codeSeparator = none ∧
      s'.validationWeight = s.validationWeight - (if sig = [] then 0 else 50) := by
  have hread := read_push32 hpubkey (0xac :: after)
  have hop : Token.read 0xac after = some (⟨0xac, []⟩, after) :=
    Interpreter.Token.read_of_lt (by decide) after
  have hbytes : singleKeyTapscript pubkey ++ after = 0x20 :: (pubkey ++ 0xac :: after) := by
    simp [singleKeyTapscript]
  rw [hbytes, Interpreter.run_cons_of_read _ hread, Interpreter.step_push (by simp)
    (by simp [hpubkey]) (by simp [hcond]) (by simp [halt]; omega)]
  simp only
  rw [Interpreter.run_cons_of_read _ hop, Interpreter.step_tapscript_exec hv (by simp [hcond])
    (by simp) rfl]
  simp only [show Opcode.ofByte 0xac = .checkSig false from rfl, Interpreter.execute,
    Interpreter.checkSig, hstack]
  rw [Interpreter.checkSignature_tapscript hv (by simpa using hcs) hpubkey]
  have hlen : rest.length + 1 < 1000 := by simpa [hstack] using hroom
  by_cases hs : sig = []
  · subst hs
    simp only [ite_true, bind, Except.bind, Bool.false_eq_true, ite_false,
      Interpreter.checkStackSize, List.length_cons, halt, List.length_nil, Int.sub_zero]
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl, by simp [Interpreter.encodeBool], hcond, rfl, hcs, rfl⟩
  · have hok := hsig.resolve_left hs
    simp only [hs, ite_false] at hweight ⊢
    simp only [show ¬ s.validationWeight - 50 < 0 by omega, ite_false, hok, bind, Except.bind,
      ite_true, Bool.false_eq_true, Interpreter.checkStackSize, List.length_cons, halt,
      List.length_nil]
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl, by simpa using encodeBool_eq_encode true, hcond, rfl, hcs, rfl⟩

/-- In an executing tapscript branch with no executed `OP_CODESEPARATOR`
and an empty altstack, `<k> OP_NUMEQUAL` for `k` from 1 to 16 (pushed as
`OP_k`), on a stack holding exactly the count `k`, finishes the script with
the single element `[0x01]`. -/
theorem run_numEqualThreshold {ctx : Context} (hv : ctx.sigVersion = .tapscript) {k : Nat}
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) {s : ExecState}
    (hstack : s.stack = [ScriptNum.encode k]) (hcond : s.conditions = [])
    (halt : s.altStack = []) :
    ∃ s', Interpreter.run ctx [UInt8.ofNat (0x50 + k), 0x9c] s = .ok s' ∧ s'.stack = [[1]] := by
  have hop : (UInt8.ofNat (0x50 + k)).toNat = 0x50 + k := by
    simp only [UInt8.toNat_ofNat']; omega
  have hread : Token.read (UInt8.ofNat (0x50 + k)) [0x9c] =
      some (⟨UInt8.ofNat (0x50 + k), []⟩, [0x9c]) :=
    Interpreter.Token.read_of_lt (by omega) _
  have hread' : Token.read 0x9c [] = some (⟨0x9c, []⟩, []) :=
    Interpreter.Token.read_of_lt (by decide) _
  have hnum : Opcode.ofByte (UInt8.ofNat (0x50 + k)) = .pushNumber (k : Int) := by
    rw [Opcode.ofByte_of_smallNumber (by omega) (by omega)]
    congr 1
    omega
  have hk : k < 2 ^ 31 := by omega
  rw [Interpreter.run_cons_of_read _ hread, Interpreter.step_tapscript_exec hv (by simp [hcond])
    (by simp) (by rw [hnum]; rfl)]
  simp only [hnum, Interpreter.execute, Interpreter.push, hstack, bind, Except.bind,
    Interpreter.checkStackSize, List.length_cons, List.length_nil, halt]
  rw [ite_eq_right (by omega)]
  simp only
  rw [Interpreter.run_cons_of_read _ hread', Interpreter.step_tapscript_exec hv (by simp [hcond])
    (by simp) rfl]
  simp only [show Opcode.ofByte 0x9c = .numEqual false from rfl, Interpreter.execute,
    Interpreter.binary, readNumber_encode_nat hk, bind, Except.bind, Bool.false_eq_true,
    ite_false, Interpreter.boolNumber, ite_true, Interpreter.checkStackSize, List.length_cons,
    List.length_nil]
  rw [ite_eq_right (by omega)]
  simp only [Interpreter.run_nil, hcond, List.isEmpty_nil, ite_true]
  exact ⟨_, rfl, by simp only [List.cons.injEq, and_true]; decide +kernel⟩

/-! ## The pre-scan of the threshold tapscript -/

/-- Passing one ordinary token is unchanged by bytes appended after the
script. -/
theorem passesToken_append {a b : List UInt8} (h : OpSuccessScan.PassesToken a b)
    (extra : List UInt8) : OpSuccessScan.PassesToken (a ++ extra) (b ++ extra) := by
  cases a with
  | nil => exact False.elim h
  | cons op tail =>
    obtain ⟨hop, t, hread⟩ := h
    exact ⟨hop, t, Interpreter.Token.read_append hread⟩

/-- Passing a run of ordinary tokens is unchanged by bytes appended after the
script. -/
theorem reflTransGen_passesToken_append {a b : List UInt8}
    (h : Relation.ReflTransGen OpSuccessScan.PassesToken a b) (extra : List UInt8) :
    Relation.ReflTransGen OpSuccessScan.PassesToken (a ++ extra) (b ++ extra) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (passesToken_append step extra)

/-- Two scripts each made of ordinary tokens only make, concatenated, a
script of ordinary tokens only. -/
theorem reflTransGen_passesToken_append_nil {a b : List UInt8}
    (ha : Relation.ReflTransGen OpSuccessScan.PassesToken a [])
    (hb : Relation.ReflTransGen OpSuccessScan.PassesToken b []) :
    Relation.ReflTransGen OpSuccessScan.PassesToken (a ++ b) [] :=
  (reflTransGen_passesToken_append ha b).trans (by simpa using hb)

/-- A 32-byte push followed by a non-push opcode `op` outside the
`OP_SUCCESSx` set is made of ordinary tokens only. -/
theorem reflTransGen_passesToken_push32 {pubkey : List UInt8} (hpubkey : pubkey.length = 32)
    {op : UInt8} (hop : 0x4e < op.toNat) (hsuccess : isOpSuccess op = false) :
    Relation.ReflTransGen OpSuccessScan.PassesToken (0x20 :: (pubkey ++ [op])) [] :=
  Relation.ReflTransGen.head (b := [op]) ⟨by decide, _, read_push32 hpubkey [op]⟩
    (Relation.ReflTransGen.single ⟨hsuccess, _, Interpreter.Token.read_of_lt hop []⟩)

/-- The BIP342 `OP_SUCCESSx` pre-scan of the threshold tapscript, for 32-byte
keys and a threshold from 1 to 16, reads the whole script and finds no
success opcode. -/
theorem scan_thresholdTapscript {first : List UInt8} {others : List (List UInt8)} {k : Nat}
    (hfirst : first.length = 32) (hothers : ∀ pubkey ∈ others, pubkey.length = 32)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) :
    OpSuccessScan.scan (thresholdTapscript first others k) = .exhausted := by
  rw [OpSuccessScan.scan_eq_iff]
  refine ⟨[], ?_, trivial⟩
  have hchain : Relation.ReflTransGen OpSuccessScan.PassesToken
      (others.map checkSigAddChunk).flatten [] := by
    induction others with
    | nil => exact .refl
    | cons pubkey others ih =>
      exact reflTransGen_passesToken_append_nil
        (reflTransGen_passesToken_push32 (hothers _ List.mem_cons_self) (by decide) (by decide))
        (ih fun e he => hothers e (List.mem_cons_of_mem _ he))
  have hop : (UInt8.ofNat (0x50 + k)).toNat = 0x50 + k := by
    simp only [UInt8.toNat_ofNat']; omega
  have hfinal : Relation.ReflTransGen OpSuccessScan.PassesToken
      [UInt8.ofNat (0x50 + k), 0x9c] [] := by
    refine Relation.ReflTransGen.head (b := [0x9c])
      ⟨?_, _, Interpreter.Token.read_of_lt (by omega) _⟩
      (Relation.ReflTransGen.single ⟨by decide, _, Interpreter.Token.read_of_lt (by decide) _⟩)
    simp only [isOpSuccess, hop, decide_eq_false_iff_not]
    omega
  exact reflTransGen_passesToken_append_nil
    (reflTransGen_passesToken_append_nil
      (reflTransGen_passesToken_push32 hfirst (by decide) (by decide)) hchain) hfinal

/-! ## Executing the threshold tapscript -/

/-- Tapscript execution of the `k`-of-`n` threshold tapscript, for 32-byte
keys and `k` from 1 to 16, on the initial stack of one signature per key (the
first key's on top, then the others in key order), succeeds when: at most
999 keys are given; every signature is empty, or is at most 520 bytes and
the checker's Schnorr answer for it under its key at code-separator position
`0xFFFFFFFF` is success; exactly `k` signatures are non-empty; and the
validation weight is at least `50 * k`. -/
theorem executeWitnessScript_thresholdTapscript (flags : Flags) {checker : SignatureChecker}
    {validationWeight : Int} {first : List UInt8 × List UInt8}
    {pairs : List (List UInt8 × List UInt8)} {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigs : ∀ p ∈ first :: pairs,
      p.2 = [] ∨ (p.2.length ≤ 520 ∧ checker.checkSchnorr p.2 p.1 0xFFFFFFFF = .ok ()))
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
    (hn : pairs.length < 999) (hweight : 50 * (k : Int) ≤ validationWeight) :
    executeWitnessScript flags .tapscript checker validationWeight
      (thresholdTapscript first.1 (pairs.map Prod.fst) k)
      (first.2 :: pairs.map Prod.snd) = .ok () := by
  let ctx : Context := ⟨flags, .tapscript, checker,
    thresholdTapscript first.1 (pairs.map Prod.fst) k⟩
  have hsigs' : ∀ p ∈ first :: pairs, p.2 = [] ∨ ctx.checker.checkSchnorr p.2 p.1 0xFFFFFFFF =
      .ok () := fun p hp => (hsigs p hp).imp id And.right
  rw [List.countP_cons] at hcount
  obtain ⟨s₁, hrun₁, hstack₁, hcond₁, halt₁, hcs₁, hweight₁⟩ :=
    run_checkSigChunk (ctx := ctx) (s := ExecState.initial (first.2 :: pairs.map Prod.snd)
      validationWeight) (rest := pairs.map Prod.snd) rfl
      ((pairs.map fun p => checkSigAddChunk p.1).flatten ++ [UInt8.ofNat (0x50 + k), 0x9c])
      (hkeys first List.mem_cons_self) (hsigs' first List.mem_cons_self) rfl rfl rfl rfl
      (by simp [ExecState.initial]; omega)
      (by simp only [ExecState.initial]; split <;> rename_i h <;> simp [h] at hcount <;> omega)
  have hb : (if first.2 = [] then 0 else 1) = (if (!first.2.isEmpty) = true then 1 else 0) := by
    cases first.2 <;> simp
  obtain ⟨s₂, hrun₂, hstack₂, hcond₂, halt₂, hcs₂, -⟩ :=
    run_checkSigAddChain (ctx := ctx) rfl [UInt8.ofNat (0x50 + k), 0x9c] pairs
      (if first.2 = [] then 0 else 1) [] s₁
      (fun p hp => hkeys p (List.mem_cons_of_mem _ hp))
      (fun p hp => hsigs' p (List.mem_cons_of_mem _ hp)) (by rw [hstack₁, List.append_nil])
      hcond₁ halt₁
      hcs₁ (by simp [hstack₁]; omega) (by split <;> omega)
      (by
        rw [hweight₁, ExecState.initial]
        simp only
        split <;> rename_i h <;> simp [h] at hcount <;> omega)
  obtain ⟨s₃, hrun₃, hstack₃⟩ := run_numEqualThreshold (ctx := ctx) rfl hk1 hk16
    (s := s₂) (by rw [hstack₂, hb, Nat.add_comm, hcount]) hcond₂ halt₂
  have heval : eval flags .tapscript checker validationWeight
      (thresholdTapscript first.1 (pairs.map Prod.fst) k) (first.2 :: pairs.map Prod.snd) =
        .ok [[1]] := by
    simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
      ite_false]
    change (Interpreter.run ctx _ _).map _ = _
    have hbytes : thresholdTapscript first.1 (pairs.map Prod.fst) k =
        singleKeyTapscript first.1 ++ ((pairs.map fun p => checkSigAddChunk p.1).flatten ++
          [UInt8.ofNat (0x50 + k), 0x9c]) := by
      simp [thresholdTapscript, List.append_assoc, Function.comp_def]
    rw [hbytes, hrun₁]
    rw [hrun₂, hrun₃]
    simp [Except.map, hstack₃]
  have hsize : ∀ e ∈ first.2 :: pairs.map Prod.snd, e.length ≤ 520 := by
    intro e he
    rw [← List.map_cons] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rcases hsigs p hp with h | h
    · simp [h]
    · exact h.1
  have hfirst := hkeys first List.mem_cons_self
  have hothers : ∀ pubkey ∈ pairs.map Prod.fst, pubkey.length = 32 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hkeys p (List.mem_cons_of_mem _ hp)
  have hlen : ¬ 1000 < (first.2 :: pairs.map Prod.snd).length := by simp; omega
  have hany : (first.2 :: pairs.map Prod.snd).any (fun e => 520 < e.length) = false := by
    rw [List.any_eq_false]
    intro e he
    have := hsize e he
    simp only [decide_eq_true_eq]
    omega
  simp only [executeWitnessScript, scan_thresholdTapscript hfirst hothers hk1 hk16, hlen, hany,
    heval]
  simp [castToBool]

/-! ## Signing the threshold leaf -/

/-- The total length of a witness's elements is at most its serialized
size. -/
theorem sum_length_le_witnessSerializedSize (witness : List (List UInt8)) :
    (witness.map List.length).sum ≤ witnessSerializedSize witness := by
  unfold witnessSerializedSize
  suffices h : ∀ w : List (List UInt8), (w.map List.length).sum ≤
      (w.map fun e => (CompactSize.encode (UInt64.ofNat e.length)).length + e.length).sum by
    have := h witness
    omega
  intro w
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A list of byte strings each empty or at least 64 bytes long has a total
length of at least 64 times its number of non-empty strings. -/
theorem countP_mul_le_sum_length {sigs : List (List UInt8)}
    (h : ∀ e ∈ sigs, e = [] ∨ 64 ≤ e.length) :
    64 * sigs.countP (fun e => !e.isEmpty) ≤ (sigs.map List.length).sum := by
  induction sigs with
  | nil => simp
  | cons e sigs ih =>
    have ih := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    rcases h e List.mem_cons_self with rfl | he
    · simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        List.length_nil]
      omega
    · have hne : e.isEmpty = false := by
        cases e with
        | nil => simp at he
        | cons _ _ => rfl
      simp only [hne, Bool.not_false, ite_true]
      omega

/-- Under WITNESS and TAPROOT, let `script` be the `k`-of-`n` threshold
tapscript `<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD
<k> OP_NUMEQUAL` for the keys of `first :: pairs` (each 32 bytes, at most
999 of them) and `k` from 1 to 16, each key paired with its witness element.
Let the internal secret key `d'` lie in `[1, n-1]`, and take a merkle path
of at most 128 elements of 32 bytes each such that tweaking the x-only key
of `d'⋅G` towards the root computed from the script's tapscript leaf and the
path gives the output key `q` with parity `odd`. Spending `OP_1 <q>` with an
empty scriptSig and the witness made of the elements (the last key's first,
the first key's last), the script, and the control block built with `odd`,
the internal key and the path, succeeds when exactly `k` elements are
non-empty and each non-empty element is a signature: its key is `d⋅G` for
some `d`, the BIP341 hash-type rule splits it into `hashType` and `body`,
the signature hash for `hashType` with no annex and the leaf's BIP342
extension (key version 0, code-separator position `0xFFFFFFFF`) is
`sighash`, and `body` is the BIP340 signature of `sighash` with `d`. -/
theorem verifyScript_thresholdTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' : Nat} {script : List UInt8}
    {first : List UInt8 × List UInt8} {pairs : List (List UInt8 × List UInt8)} {k : Nat}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    (hscript : script = thresholdTapscript first.1 (pairs.map Prod.fst) k)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hn : pairs.length < 999)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigned : ∀ p ∈ first :: pairs, p.2 = [] ∨
      ∃ d nonce hashType body sighash, p.1 = serializeXOnly (smul d generator) ∧
        SpendContext.schnorrHashType p.2 = some (hashType, body) ∧
        Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
          (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
                  codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
        Schnorr.signWithNonce d nonce sighash.bytes = some body)
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q)) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q)
      ((first.2 :: pairs.map Prod.snd).reverse ++ [script, Taproot.ControlBlock.build
        tapscriptLeafVersion odd (serializeXOnly (smul d' generator)) path]) = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue,
    verifyTaproot_scriptPath_build flags ctx hpath hdepth htweak]
  have hsigs : ∀ p ∈ first :: pairs, p.2 = [] ∨ (p.2.length ≤ 520 ∧
      (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script))).checkSchnorr
        p.2 p.1 0xFFFFFFFF = .ok ()) := by
    intro p hp
    rcases hsigned p hp with
      h | ⟨d, nonce, hashType, body, sighash, hkey, hsplit, hsighash, hsig⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_⟩
      · rcases schnorrHashType_length hsplit with h | h <;> omega
      · rw [hkey]
        exact signatureChecker_checkSchnorr_signWithNonce ctx hsplit hsighash hsig
  have hlong : ∀ e ∈ first.2 :: pairs.map Prod.snd, e = [] ∨ 64 ≤ e.length := by
    intro e he
    rw [← List.map_cons] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rcases hsigned p hp with h | ⟨_, _, _, _, _, _, hsplit, _, _⟩
    · exact Or.inl h
    · rcases schnorrHashType_length hsplit with h | h <;> omega
  have hcount' : (first.2 :: pairs.map Prod.snd).countP (fun e => !e.isEmpty) = k := by
    rw [← List.map_cons, List.countP_map]
    exact hcount
  have hweight := countP_mul_le_sum_length hlong
  have hsum := sum_length_le_witnessSerializedSize ((first.2 :: pairs.map Prod.snd).reverse ++
    [script, Taproot.ControlBlock.build tapscriptLeafVersion odd
      (serializeXOnly (smul d' generator)) path])
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] at hsum
  rw [hcount'] at hweight
  subst hscript
  exact executeWitnessScript_thresholdTapscript flags hk1 hk16 hkeys hsigs hcount hn
    (by omega)

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
(with parity `odd`) is the output key `tweakPubKey` gives for the internal
key `d'⋅G` (with `d'` in `[1, n-1]`) and the root computed from the
threshold tapscript `script` for the keys of `first :: pairs` and `k`, and a
merkle path of at most 128 elements of 32 bytes each; the input's witness is
the elements of `first :: pairs` in reverse, the script, and the control
block built from `odd`, the internal key and the path; and the conditions
of `verifyScript_thresholdTapscript` on keys, threshold and signatures hold
for the signature hash over the coins' outputs. -/
theorem scriptCheck_thresholdTapscript {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' : Nat} {script : List UInt8}
    {first : List UInt8 × List UInt8} {pairs : List (List UInt8 × List UInt8)} {k : Nat}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    (hscript : script = thresholdTapscript first.1 (pairs.map Prod.fst) k)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hn : pairs.length < 999)
    (hkeys : ∀ p ∈ first :: pairs, p.1.length = 32)
    (hsigned : ∀ p ∈ first :: pairs, p.2 = [] ∨
      ∃ d nonce hashType body sighash, p.1 = serializeXOnly (smul d generator) ∧
        SpendContext.schnorrHashType p.2 = some (hashType, body) ∧
        Sighash.taproot (coins.map Coin.output) tx i hashType none
          (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
                  codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
        Schnorr.signWithNonce d nonce sighash.bytes = some body)
    (hcount : (first :: pairs).countP (fun p => !p.2.isEmpty) = k)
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
    (hwitnessStack : tx.inputWitness i = (first.2 :: pairs.map Prod.snd).reverse ++
      [script, Taproot.ControlBlock.build tapscriptLeafVersion odd
        (serializeXOnly (smul d' generator)) path]) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_thresholdTapscript hwitness htaproot ⟨coins.map Coin.output, i, tx⟩ hscript
      hk1 hk16 hn hkeys hsigned hcount hd0 hdn hpath hdepth htweak]
  rfl

end BtcLean.Script
