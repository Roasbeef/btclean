import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # Completeness of Taproot spends that carry an annex

  `KeyPathSpend.lean` and `ScriptPathSpend.lean` prove that an honest
  key-path spend and an honest single-key script-path spend pass
  `scriptCheck` when the witness has no annex. BIP341 lets either spend
  append an annex: a last witness element, in a witness of at least two
  elements, whose first byte is `0x50`. `verifyTaproot` removes it with
  `Taproot.stripAnnex` before interpreting the rest of the witness, and
  passes it to the signature checker, where it enters the signature hash
  (`sha_annex`). This module proves the two spends with an annex appended.

  The annex changes three things, and each is handled here.

  * The rest of the witness. Stripping removes exactly the annex
    (`Taproot.stripAnnex_of_annex?_eq_some`), so the key path sees the one
    signature and the script path sees the same inputs, script and control
    block as without an annex.
  * The signature hash. The signer signs the BIP341 signature hash computed
    with `some annex`, and the checker computes it with the same annex.
  * The tapscript validation weight. BIP342 starts the budget at the
    serialized size of the whole witness, annex included, plus 50, so the
    budget is still at least 50, which pays for the one signature.

  Checked claims:
  * `annex?_append_annex`, `stripAnnex_append_annex`: a witness of at least
    one element followed by an element that starts with `0x50` has that
    element as its annex, and stripping removes exactly it.
  * `verifyScript_keyPath_tweakSecKey_annex`,
    `scriptCheck_keyPath_tweakSecKey_annex`: a key-path spend whose witness
    is the signature followed by an annex, signed with the tweaked secret
    key over the signature hash that commits to that annex, passes
    `verifyScript` and `scriptCheck`.
  * `verifyTaproot_scriptPath_build_annex`: the Taproot spend of a witness
    made of a script's initial stack, the script, the control block built
    for it and an annex is the tapscript execution of the script on that
    stack, with that annex, the leaf's tapleaf hash, and the initial
    validation weight of the whole witness's serialized size plus 50.
  * `signatureChecker_checkSchnorr_signWithNonce_annex`: the tapscript
    checker of a spend with an annex accepts a BIP340 signature made with
    `d` over the leaf's signature hash that commits to that annex, under
    the key `d⋅G`.
  * `verifyScript_singleKeyTapscript_annex`,
    `scriptCheck_singleKeyTapscript_annex`: a single-key script-path spend
    whose witness ends in an annex, signed with the leaf's key over the
    signature hash that commits to that annex, passes `verifyScript` and
    `scriptCheck`.
-/

namespace BtcLean.Script

open Secp256k1 Secp256k1.Point

/-! ## The annex of a witness -/

/-- A non-empty witness followed by an element that starts with `0x50` has
that element as its annex. -/
theorem annex?_append_annex {rest : List (List UInt8)} (hrest : rest ≠ [])
    {annex : List UInt8} (hannex : annex.head? = some Taproot.annexTag) :
    Taproot.annex? (rest ++ [annex]) = some annex := by
  rw [Taproot.annex?_eq_some_iff]
  refine ⟨?_, List.getLast?_concat .., hannex⟩
  have : 1 ≤ rest.length := List.length_pos_iff.mpr hrest
  simp only [List.length_append, List.length_singleton]
  omega

/-- Stripping the annex from a non-empty witness followed by an element that
starts with `0x50` leaves the witness without that element. -/
theorem stripAnnex_append_annex {rest : List (List UInt8)} (hrest : rest ≠ [])
    {annex : List UInt8} (hannex : annex.head? = some Taproot.annexTag) :
    Taproot.stripAnnex (rest ++ [annex]) = rest := by
  rw [Taproot.stripAnnex_of_annex?_eq_some (annex?_append_annex hrest hannex),
    List.dropLast_concat]

/-! ## The key path with an annex -/

/-- Under WITNESS and TAPROOT, take an internal secret key `d'` in `[1, n-1]`
whose x-only public key `tweakPubKey` turns into the output key `q` for
`merkleRoot`. Spending the scriptPubKey `OP_1 <q>` with an empty scriptSig
and the two-element witness `[element, annex]`, where `annex` starts with
`0x50`, succeeds when the BIP341 hash-type rule splits `element` into
`hashType` and `sig`, the BIP341 signature hash of the input for `hashType`
with that annex (and no script-path extension) is `sighash`, and `sig` is
the BIP340 signature of `sighash` with the tweaked secret key
`tweakSecKey d' merkleRoot`. -/
theorem verifyScript_keyPath_tweakSecKey_annex {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' k : Nat}
    {merkleRoot : List UInt8} {odd : Bool} {q : List UInt8} {hashType : UInt8}
    {element sig annex : List UInt8} {sighash : Hash256} (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hannex : annex.head? = some Taproot.annexTag)
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType (some annex) none =
      some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q) [element, annex] = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue]
  have ha : Taproot.annex? [element, annex] = some annex :=
    annex?_append_annex (rest := [element]) (by simp) hannex
  have hstrip : Taproot.stripAnnex [element, annex] = [element] :=
    stripAnnex_append_annex (rest := [element]) (by simp) hannex
  simp only [verifyTaproot, hstrip, ha, List.reverse_singleton]
  rw [SpendContext.checkSchnorrSignature_eq_ok_iff]
  exact ⟨hashType, sig, sighash, hsplit, hsighash,
    Taproot.verify_signWithNonce_tweakSecKey hd0 hdn htweak hsig⟩

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
is the output key `tweakPubKey` gives for the internal key `d'⋅G` (with `d'`
in `[1, n-1]`) and `merkleRoot`; the input's witness is `[element, annex]`
with `annex` starting with `0x50`; the BIP341 hash-type rule splits
`element` into `hashType` and `sig`; the BIP341 signature hash of the input
for `hashType`, over the coins' outputs and with that annex, is `sighash`;
and `sig` is the BIP340 signature of `sighash` with the tweaked secret key
`tweakSecKey d' merkleRoot`. -/
theorem scriptCheck_keyPath_tweakSecKey_annex {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' k : Nat} {merkleRoot : List UInt8} {odd : Bool}
    {q : List UInt8} {hashType : UInt8} {element sig annex : List UInt8} {sighash : Hash256}
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = [element, annex])
    (hannex : annex.head? = some Taproot.annexTag)
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType (some annex) none =
      some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_keyPath_tweakSecKey_annex hwitness htaproot ⟨coins.map Coin.output, i, tx⟩
      hd0 hdn htweak hannex hsplit hsighash hsig]
  rfl

/-! ## The script path with an annex -/

/-- With TAPROOT handled by the caller, take a merkle path of at most 128
elements of 32 bytes each, and an internal key that `tweakPubKey` turns into
the output key `q` with parity `odd` for the root computed from the
tapscript leaf `script` and that path. Then the Taproot spend whose witness
is the script's initial stack `inputs` (top first, so the witness holds it
reversed), the script, the control block built with `odd`, the internal key
and the path, and an element `annex` that starts with `0x50`, is exactly
the tapscript execution of `script` on `inputs`, with `annex` as the annex,
the leaf's tapleaf hash, and the initial validation weight of the whole
witness's serialized size (annex included) plus 50. -/
theorem verifyTaproot_scriptPath_build_annex (flags : Flags) (ctx : SpendContext) {odd : Bool}
    {internalKey script q annex : List UInt8} {path inputs : List (List UInt8)}
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey internalKey
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hannex : annex.head? = some Taproot.annexTag) :
    verifyTaproot flags ctx
        (inputs.reverse ++
          [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path, annex])
        q =
      executeWitnessScript flags .tapscript
        (ctx.signatureChecker (some annex) (some (tapleafHash tapscriptLeafVersion script)))
        (witnessSerializedSize (inputs.reverse ++
          [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path,
            annex]) + 50)
        script inputs := by
  have hkey : internalKey.length = 32 := by
    by_contra h
    rw [Taproot.tweakPubKey_eq_none_of_length_ne _ h] at htweak
    cases htweak
  have hsplit : inputs.reverse ++
      [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path, annex] =
        (inputs.reverse ++
          [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path]) ++
          [annex] := by simp
  have hne : inputs.reverse ++
      [script, Taproot.ControlBlock.build tapscriptLeafVersion odd internalKey path] ≠ [] := by
    simp
  have ha := annex?_append_annex hne hannex
  have hstrip := stripAnnex_append_annex hne hannex
  rw [← hsplit] at ha hstrip
  have hparse := Taproot.ControlBlock.parse_build odd (leafVersion := tapscriptLeafVersion)
    (by decide) hkey hpath hdepth
  have hcommit := Taproot.ControlBlock.verifyScriptPath_build (by decide) hpath hdepth htweak
  simp only [verifyTaproot, hstrip, ha, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_reverse, List.cons_append, hparse, hcommit,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

/-- In tapscript, the checker of a spend with the annex `annex` and the
tapleaf hash of `script` accepts, at code-separator position `0xFFFFFFFF`, a
witness element that the BIP341 hash-type rule splits into `hashType` and
`sig`, under the key `d⋅G`, when `sig` is the BIP340 signature with `d` of
the signature hash for `hashType` with that annex and the BIP342 extension
of that leaf (key version 0, code-separator position `0xFFFFFFFF`). -/
theorem signatureChecker_checkSchnorr_signWithNonce_annex (ctx : SpendContext)
    {annex script : List UInt8} {d k : Nat} {hashType : UInt8} {element sig : List UInt8}
    {sighash : Hash256}
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType (some annex)
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    (ctx.signatureChecker (some annex)
        (some (tapleafHash tapscriptLeafVersion script))).checkSchnorr
      element (serializeXOnly (smul d generator)) 0xFFFFFFFF = .ok () := by
  rw [SpendContext.signatureChecker_checkSchnorr]
  have hok : ctx.checkSchnorrSignature (some annex)
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script,
              codeSeparatorPosition := 0xFFFFFFFF })
      element (serializeXOnly (smul d generator)) = .ok () :=
    (SpendContext.checkSchnorrSignature_eq_ok_iff _ _ _ _ _).mpr
      ⟨hashType, sig, sighash, hsplit, hsighash, Schnorr.verify_signWithNonce hsig⟩
  rw [hok]
  rfl

/-- Under WITNESS and TAPROOT, let `script` be the single-key tapscript
`<d⋅G> OP_CHECKSIG` for a signing key `d`, and let the internal secret key
`d'` lie in `[1, n-1]`. Take a merkle path of at most 128 elements of 32
bytes each such that tweaking the x-only key of `d'⋅G` towards the root
computed from the script's tapscript leaf and the path gives the output key
`q` with parity `odd`. Spending `OP_1 <q>` with an empty scriptSig and the
witness `[element, script, controlBlock, annex]`, where the control block is
built with `odd`, the internal key and the path and `annex` starts with
`0x50`, succeeds when the BIP341 hash-type rule splits `element` into
`hashType` and `sig`, the signature hash for `hashType` with that annex and
the leaf's BIP342 extension (key version 0, code-separator position
`0xFFFFFFFF`) is `sighash`, and `sig` is the BIP340 signature of `sighash`
with `d`. -/
theorem verifyScript_singleKeyTapscript_annex {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' d k : Nat}
    {script : List UInt8} {path : List (List UInt8)} {odd : Bool} {q : List UInt8}
    {hashType : UInt8} {element sig annex : List UInt8} {sighash : Hash256}
    (hscript : script = singleKeyTapscript (serializeXOnly (smul d generator)))
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ Taproot.ControlBlock.maxPathLength)
    (htweak : Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q))
    (hannex : annex.head? = some Taproot.annexTag)
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType (some annex)
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q)
      [element, script, Taproot.ControlBlock.build tapscriptLeafVersion odd
        (serializeXOnly (smul d' generator)) path, annex] = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue]
  have h := verifyTaproot_scriptPath_build_annex flags ctx (inputs := [element]) hpath hdepth
    htweak hannex
  simp only [List.reverse_singleton, List.singleton_append] at h
  rw [h]
  have hsize := schnorrHashType_length hsplit
  have hcheck := signatureChecker_checkSchnorr_signWithNonce_annex ctx hsplit hsighash hsig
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
`[element, script, controlBlock, annex]` with the control block built from
`odd`, the internal key and the path, and `annex` starting with `0x50`; the
BIP341 hash-type rule splits `element` into `hashType` and `sig`; the
signature hash of the input for `hashType`, over the coins' outputs, with
that annex and the leaf's BIP342 extension (key version 0, code-separator
position `0xFFFFFFFF`), is `sighash`; and `sig` is the BIP340 signature of
`sighash` with `d`. -/
theorem scriptCheck_singleKeyTapscript_annex {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' d k : Nat} {script : List UInt8}
    {path : List (List UInt8)} {odd : Bool} {q : List UInt8} {hashType : UInt8}
    {element sig annex : List UInt8} {sighash : Hash256}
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
        path, annex])
    (hannex : annex.head? = some Taproot.annexTag)
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType (some annex)
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash)
    (hsig : Schnorr.signWithNonce d k sighash.bytes = some sig) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_singleKeyTapscript_annex hwitness htaproot ⟨coins.map Coin.output, i, tx⟩
      hscript hd0 hdn hpath hdepth htweak hannex hsplit hsighash hsig]
  rfl

end BtcLean.Script
