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
      element (serializeXOnly (smul d generator)) 0xFFFFFFFF = .ok () := by
  rw [SpendContext.signatureChecker_checkSchnorr]
  have hok : ctx.checkSchnorrSignature none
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

end BtcLean.Script
