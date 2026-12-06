import BtcLean.Script.Spend.Properties
import BtcLean.Script.Spend.Reconcile
import BtcLean.Crypto.Secp256k1.EcdsaSign

/-!
  # Running the standard ECDSA scripts

  The pieces the ECDSA sign-then-spend theorems (`P2pkhSpend` and the
  modules after it) share: facts about the signature bytes `Ecdsa.sign` and
  `Der.encode` produce, equations for running push-only scripts and the
  key-hash script `OP_DUP OP_HASH160 <h> OP_EQUALVERIFY OP_CHECKSIG` in the
  interpreter, and the effect of legacy `FindAndDelete` on the standard
  scripts.

  The interpreter is run symbolically: each lemma rewrites `run` one token
  at a time (`run_pushEncoding_append`, `run_opcode`) and evaluates the
  step on the explicit state. The ECDSA verdict stays abstract in the
  interpreter lemmas (any `SignatureChecker`), so they serve legacy and
  witness v0 spends alike.

  Checked claims:
  * `checkSignatureEncoding_encode`: `Der.encode r s ++ [hashType]` passes
    the consensus BIP66 rule under every flag set, for `r` and `s` below
    `n`.
  * `SpendContext.checkEcdsa_encode_sign`: the transaction checker accepts
    that signature when `(r, s)` is `Ecdsa.sign d k` of the ECDSA signature
    hash for the script code and hash type, under a key that parses to
    `d·G`.
  * `run_pushEncoding_append`, `run_pushes_append`, `eval_pushes`: canonical
    pushes of at most 75 bytes push their bytes, the last on top.
  * `run_opcode`: an opcode above `OP_PUSHDATA4` other than
    `OP_CODESEPARATOR` is one step on a payload-free token.
  * `eval_keyHashScript`: the key-hash script for the hash of `pubkey`, on
    the stack `pubkey sig`, leaves the checker's ECDSA verdict.
  * `Sighash.findAndDeleteFrom_token_append`, `findAndDelete_keyHashScript`:
    removal passes over tokens the pattern does not start; the key-hash
    script loses nothing to the push of a signature that is not the key
    hash.
  * `parseSec1_length`, `encode_append_length_le`: keys are 33 or 65 bytes
    and signatures at most 73, so both are direct pushes.
  * `parseSec1_serializeCompressed_smul`,
    `parseSec1_serializeUncompressed_smul`: for `d` in `[1, n-1]` the SEC1
    encodings of `d·G` parse back to `d·G`.
  * `verifyScript_eq_verifyLegacy`: a scriptPubKey that is neither a witness
    program nor P2SH is verified by the plain rule, given an empty witness
    under WITNESS.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1

/-! ## The signature bytes -/

/-- The strict DER encoding of a pair `(r, s)` below `n`, followed by any
hash-type byte, passes the interpreter's consensus encoding rule under every
flag set. -/
theorem checkSignatureEncoding_encode (flags : Flags) {r s : Nat} (hr : r < groupOrder)
    (hs : s < groupOrder) (hashType : UInt8) :
    checkSignatureEncoding flags (Der.encode r s ++ [hashType]) = .ok () := by
  have h : isValidSignatureEncoding (Der.encode r s ++ [hashType]) = true := by
    rw [isValidSignatureEncoding_eq_der, Der.isValidSignatureEncoding_append_singleton,
      Der.isStrict_encode hr hs]
  simp [checkSignatureEncoding, h]


/-- For a nonce `k` in `[1, n-1]`, a public key that parses to `d·G`, and a
script code and signature version (legacy or witness v0) whose ECDSA
signature hash for `hashType` is `sighash`, the transaction checker accepts
`Der.encode r s ++ [hashType]` when `(r, s)` is `Ecdsa.sign d k` of that
signature hash. -/
theorem SpendContext.checkEcdsa_encode_sign (ctx : SpendContext) {d k r s : Nat}
    {hashType : UInt8} {pubkey scriptCode : List UInt8} {sigVersion : SigVersion}
    {sighash : Hash256} (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hsighash : ctx.ecdsaSighash scriptCode sigVersion hashType.toUInt32 = some sighash)
    (hsign : Ecdsa.sign d k (natOfBytes sighash.bytes) = some (r, s)) :
    ctx.checkEcdsa (Der.encode r s ++ [hashType]) pubkey scriptCode sigVersion = true := by
  simp only [SpendContext.checkEcdsa, List.getLast?_concat, List.dropLast_concat, hsighash]
  exact Ecdsa.verifyEncoded_encode_sign_of_parseSec1 hk0 hkn sighash.2 hsign hpk

/-! ## Running pushes and opcodes -/

/-- In an executing branch with room on the stack, running a canonical push
of at most 75 bytes followed by more script pushes the bytes and continues
with the rest. -/
theorem run_pushEncoding_append {ctx : Context} {data rest : List UInt8} {s : ExecState}
    (hdata : data.length ≤ 75) (hexec : s.conditions.all id = true)
    (hroom : s.stack.length + s.altStack.length < 1000) :
    run ctx (pushEncoding data ++ rest) s =
      run ctx rest { s with stack := data :: s.stack, opcodePosition := s.opcodePosition + 1 } := by
  have henc : pushEncoding data = UInt8.ofNat data.length :: data := by
    simp [pushEncoding, show data.length < 0x4c by omega]
  have hread := Token.read_append (extra := rest) (read_directPush hdata)
  rw [henc, List.cons_append, run_cons_of_read _ hread,
    step_push (by simp only [UInt8.toNat_ofNat']; omega) (by simp only; omega) hexec hroom]
  rfl

/-- An opcode byte above `OP_PUSHDATA4` other than `OP_CODESEPARATOR` runs as
one step on a token without payload, then the rest of the script runs. -/
theorem run_opcode {ctx : Context} {op : UInt8} {rest : List UInt8} {s : ExecState}
    (hop : 0x4e < op.toNat) (hsep : op ≠ 0xab) :
    run ctx (op :: rest) s =
      match step ctx ⟨op, []⟩ 0 s with
      | .error e => .error e
      | .ok next => run ctx rest next := by
  rw [run_cons_of_read _ (Token.read_of_lt hop rest), step_nextByte _ 0 hsep]
  rfl


/-! ## The key-hash script -/

/-- The script code a legacy or witness v0 signature check in `script`
commits to when no `OP_CODESEPARATOR` ran: the script with every canonical
push of the signature removed under `SigVersion.base`, the script itself
under witness v0. -/
def ecdsaScriptCode (sigVersion : SigVersion) (script sig : List UInt8) : List UInt8 :=
  if sigVersion = .base then findAndDelete script (pushEncoding sig) else script

/-- Under a legacy or witness v0 signature version, the key-hash script
`OP_DUP OP_HASH160 <h> OP_EQUALVERIFY OP_CHECKSIG` for the 20-byte hash
`h` of `pubkey`, run on the stack `pubkey sig` (top first) above at most
900 more elements, with a signature that passes the consensus encoding rule,
leaves the checker's ECDSA verdict on the signature, key and script code on
top of the other elements. -/
theorem eval_keyHashScript {flags : Flags} {sigVersion : SigVersion}
    (hsv : sigVersion ≠ .tapscript) (checker : SignatureChecker) {h pubkey sig : List UInt8}
    (rest : List (List UInt8)) (hh : h.length = 20) (hhash : Hash160.hash160 pubkey = h)
    (hroom : rest.length ≤ 900) (henc : checkSignatureEncoding flags sig = .ok ()) :
    eval flags sigVersion checker 0 (payToWitnessKeyHashScript h) (pubkey :: sig :: rest) =
      .ok (encodeBool (checker.checkEcdsa sig pubkey
        (ecdsaScriptCode sigVersion (payToWitnessKeyHashScript h) sig) sigVersion) :: rest) := by
  have hpre : sigVersion.isPreTapscript = true := by
    cases sigVersion <;> simp_all [SigVersion.isPreTapscript]
  have hscript : payToWitnessKeyHashScript h =
      0x76 :: 0xa9 :: (pushEncoding h ++ [0x88, 0xac]) := rfl
  simp only [eval, evalState]
  rw [ite_eq_right (by simp [payToWitnessKeyHashScript, pushEncoding, hh])]
  have hdup : Opcode.ofByte 0x76 = .dup := rfl
  have hhash160 : Opcode.ofByte 0xa9 = .hash160 := rfl
  have hequal : Opcode.ofByte 0x88 = .equal true := rfl
  have hchecksig : Opcode.ofByte 0xac = .checkSig false := rfl
  have hfit : ¬ 1000 < rest.length + 1 + 1 + 1 := by omega
  rw [hscript, run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, hpre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self,
    ExecState.initial, zero_add, Nat.not_ofNat_lt_one, Opcode.isDisabled, hdup, Bool.false_eq_true,
    List.all_nil, execute, applyShuffle, shuffle, checkStackSize, List.length_cons, add_zero, hfit]
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, hpre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, Nat.reduceAdd,
    Order.lt_two_iff, Nat.not_ofNat_le_one, Opcode.isDisabled, hhash160, Bool.false_eq_true,
    List.all_nil, execute, hashTop, checkStackSize, List.length_cons, add_zero, hfit]
  rw [run_pushEncoding_append (by omega) rfl
    (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, hpre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, Nat.reduceAdd,
    hhash, Opcode.isDisabled, hequal, Bool.false_eq_true, List.all_nil, execute, equal,
    checkStackSize, List.length_cons, add_zero, Order.lt_add_one_iff, Nat.reduceLeDiff,
    show ¬ 999 ≤ rest.length by omega]
  rw [run_opcode (by decide) (by decide)]
  cases sigVersion with
  | tapscript => exact absurd rfl hsv
  | base =>
    simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, hchecksig, Opcode.isDisabled,
      execute, checkSig, checkSignature, henc, bind, Except.bind, checkStackSize,
      show ¬ 1000 ≤ rest.length by omega, run_nil, Except.map, ecdsaScriptCode, scriptCode]
  | witnessV0 =>
    simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, hchecksig, Opcode.isDisabled,
      execute, checkSig, checkSignature, henc, bind, Except.bind, checkStackSize,
      show ¬ 1000 ≤ rest.length by omega, run_nil, Except.map, ecdsaScriptCode, scriptCode]


/-! ## Signature removal from the standard scripts -/

/-- Signature removal (`Sighash.findAndDeleteFrom`) passes over a whole token
at the front of the bytes unchanged when the pattern does not start there. -/
theorem Sighash.findAndDeleteFrom_token_append {pattern : List UInt8} {op : UInt8}
    {tail rest : List UInt8} {t : Token} (hread : Token.read op tail = some (t, []))
    (hnot : ¬ pattern <+: op :: (tail ++ rest)) :
    Sighash.findAndDeleteFrom pattern (op :: (tail ++ rest)) =
      op :: tail ++ Sighash.findAndDeleteFrom pattern rest := by
  have hread' := Token.read_append (extra := rest) hread
  have hsize := (Token.read_consumes hread).2.2.2
  rw [Sighash.findAndDeleteFrom, ite_eq_right (fun h => hnot h.2)]
  simp only [List.nil_append] at hread'
  split
  · rename_i h; rw [hread'] at h; cases h
  · rename_i t' rest' h
    rw [hread'] at h
    cases h
    simp only [List.length_cons, List.length_nil, Nat.add_zero] at hsize
    rw [← List.cons_append, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega)]

/-- The first byte of the canonical push of at most 75 bytes is their
count. -/
theorem pushEncoding_of_length_le {data : List UInt8} (h : data.length ≤ 75) :
    pushEncoding data = UInt8.ofNat data.length :: data := by
  simp [pushEncoding, show data.length < 0x4c by omega]

/-- The canonical push of at most 75 bytes is not a prefix of bytes starting
with an opcode above 75. -/
theorem not_pushEncoding_prefix_of_lt {data : List UInt8} (h : data.length ≤ 75) {op : UInt8}
    (hop : 75 < op.toNat) (rest : List UInt8) : ¬ pushEncoding data <+: op :: rest := by
  rw [pushEncoding_of_length_le h, List.cons_prefix_cons]
  rintro ⟨heq, -⟩
  rw [← heq, UInt8.toNat_ofNat'] at hop
  omega

/-- The canonical push of at most 75 bytes `data` is a prefix of the direct
push of `item` followed by more bytes only if `data` is `item`. -/
theorem eq_of_pushEncoding_prefix {data item : List UInt8} (h : data.length ≤ 75)
    (hitem : item.length ≤ 75) (rest : List UInt8)
    (hp : pushEncoding data <+: pushEncoding item ++ rest) : data = item := by
  rw [pushEncoding_of_length_le h, pushEncoding_of_length_le hitem, List.cons_append,
    List.cons_prefix_cons] at hp
  obtain ⟨hlen, hpre⟩ := hp
  have hlen' : data.length = item.length := by
    have := congrArg UInt8.toNat hlen
    simp only [UInt8.toNat_ofNat'] at this
    omega
  obtain ⟨tail, htail⟩ := hpre
  have := congrArg (List.take item.length) htail
  rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)] at this

/-- The key-hash script keeps every byte under removal of the canonical push
of a signature of at most 75 bytes that is not the 20-byte key hash. -/
theorem findAndDelete_keyHashScript {h sig : List UInt8} (hh : h.length = 20)
    (hsig : sig.length ≤ 75) (hne : sig ≠ h) :
    findAndDelete (payToWitnessKeyHashScript h) (pushEncoding sig) =
      payToWitnessKeyHashScript h := by
  have hpush : pushEncoding h = 0x14 :: h := by
    rw [pushEncoding_of_length_le (by omega), hh]; rfl
  have hread : Token.read 0x14 h = some (⟨0x14, h⟩, []) := by
    have := read_directPush (data := h) (by omega)
    rwa [hh] at this
  rw [findAndDelete_eq_sighash_findAndDelete, Sighash.findAndDelete]
  have e : payToWitnessKeyHashScript h =
      0x76 :: ([] ++ (0xa9 :: ([] ++ (0x14 :: (h ++ (0x88 :: ([] ++ (0xac :: ([] ++ [])))))))))
      := by
    simp [payToWitnessKeyHashScript, hpush]
  rw [e]
  rw [Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt hsig (by decide) _),
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt hsig (by decide) _),
    Sighash.findAndDeleteFrom_token_append hread
      (fun hp => hne (eq_of_pushEncoding_prefix hsig (by omega) _ (by rwa [hpush]))),
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt hsig (by decide) _),
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt hsig (by decide) _)]
  simp [Sighash.findAndDeleteFrom]


/-! ## Keys and lengths -/

/-- A byte string that parses as a SEC1 public key is 33 or 65 bytes long. -/
theorem parseSec1_length {bytes : List UInt8} {P : Point} (h : parseSec1 bytes = some P) :
    bytes.length = 33 ∨ bytes.length = 65 := by
  match bytes with
  | [] => simp [parseSec1] at h
  | tag :: rest =>
    simp only [parseSec1] at h
    split_ifs at h with h₁ h₂
    · exact Or.inl (by simp [h₁.1])
    · exact Or.inr (by simp [h₂.1])

/-- For `d` in `[1, n-1]`, `d·G` is an affine point on the curve. -/
theorem exists_smul_generator_eq_affine {d : Nat} (hd0 : 0 < d) (hdn : d < groupOrder) :
    ∃ x y, Point.smul d Point.generator = Point.affine x y ∧ (Point.affine x y).OnCurve := by
  have hP := Point.smul_onCurve Point.generator_onCurve d
  have hne : Point.smul d Point.generator ≠ Point.infinity := by
    rw [Ne, Point.smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt hd0 hdn
  generalize hQ : Point.smul d Point.generator = Q at hP hne
  cases Q with
  | infinity => exact absurd rfl hne
  | affine x y => exact ⟨x, y, rfl, hP⟩

/-- For `d` in `[1, n-1]`, the compressed SEC1 encoding of `d·G` parses back
to `d·G`. -/
theorem parseSec1_serializeCompressed_smul {d : Nat} (hd0 : 0 < d) (hdn : d < groupOrder) :
    parseSec1 (serializeCompressed (Point.smul d Point.generator)) =
      some (Point.smul d Point.generator) := by
  obtain ⟨x, y, hQ, hP⟩ := exists_smul_generator_eq_affine hd0 hdn
  rw [hQ]
  exact parseSec1_serializeCompressed hP

/-- For `d` in `[1, n-1]`, the uncompressed SEC1 encoding of `d·G` parses
back to `d·G`. -/
theorem parseSec1_serializeUncompressed_smul {d : Nat} (hd0 : 0 < d) (hdn : d < groupOrder) :
    parseSec1 (serializeUncompressed (Point.smul d Point.generator)) =
      some (Point.smul d Point.generator) := by
  obtain ⟨x, y, hQ, hP⟩ := exists_smul_generator_eq_affine hd0 hdn
  rw [hQ]
  exact parseSec1_serializeUncompressed hP

/-- The strict DER encoding of a pair `(r, s)` below `n` with a hash-type
byte appended is at most 73 bytes long. -/
theorem encode_append_length_le {r s : Nat} (hr : r < groupOrder) (hs : s < groupOrder)
    (hashType : UInt8) : (Der.encode r s ++ [hashType]).length ≤ 73 := by
  have h : isValidSignatureEncoding (Der.encode r s ++ [hashType]) = true := by
    rw [isValidSignatureEncoding_eq_der, Der.isValidSignatureEncoding_append_singleton,
      Der.isStrict_encode hr hs]
  exact (isValidSignatureEncoding_length h).2

/-! ## Push-only scripts -/

/-- In an executing branch with room on the stack, running the canonical
pushes of items of at most 75 bytes each, followed by more script, pushes the
items in order (the last one ends on top) and continues with the rest. -/
theorem run_pushes_append {ctx : Context} (items : List (List UInt8)) {rest : List UInt8}
    {s : ExecState} (hitems : ∀ item ∈ items, item.length ≤ 75) (hexec : s.conditions = [])
    (hroom : s.stack.length + s.altStack.length + items.length ≤ 1000) :
    run ctx (items.flatMap pushEncoding ++ rest) s =
      run ctx rest { s with
        stack := items.reverse ++ s.stack, opcodePosition := s.opcodePosition + items.length } := by
  induction items generalizing s with
  | nil => simp
  | cons item items ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    rw [run_pushEncoding_append (hitems item (by simp)) (by simp [hexec])
      (by simp at hroom; omega)]
    refine (ih (s := { s with stack := item :: s.stack, opcodePosition := s.opcodePosition + 1 })
      (fun x hx => hitems x (by simp [hx])) hexec (by simp at hroom ⊢; omega)).trans ?_
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- A script of the canonical pushes of at most 100 items of at most 75
bytes each, run on a stack with room for them, returns the items on top of
the stack, the last one on top. -/
theorem eval_pushes {flags : Flags} {sigVersion : SigVersion} {checker : SignatureChecker}
    {validationWeight : Int} (items : List (List UInt8)) (stack : List (List UInt8))
    (hitems : ∀ item ∈ items, item.length ≤ 75) (hcount : items.length ≤ 100)
    (hroom : stack.length + items.length ≤ 1000) :
    eval flags sigVersion checker validationWeight (items.flatMap pushEncoding) stack =
      .ok (items.reverse ++ stack) := by
  have hlen : (items.flatMap pushEncoding).length ≤ 76 * items.length := by
    rw [List.length_flatMap]
    have : ∀ item ∈ items, (pushEncoding item).length ≤ 76 := fun item h => by
      rw [pushEncoding_of_length_le (hitems item h)]; simp; have := hitems item h; omega
    calc (items.map fun item => (pushEncoding item).length).sum
        ≤ (items.map fun _ => 76).sum := List.sum_le_sum (by simpa using this)
      _ = 76 * items.length := by simp [Nat.mul_comm]
  simp only [eval, evalState]
  rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)]
  have := run_pushes_append (ctx := ⟨flags, sigVersion, checker, items.flatMap pushEncoding⟩)
    (rest := []) items (s := ExecState.initial stack validationWeight) hitems rfl
    (by simp [ExecState.initial]; omega)
  rw [List.append_nil] at this
  rw [this]
  simp [run_nil, ExecState.initial, Except.map]


/-! ## Bare scripts -/

/-- A scriptPubKey that is neither a witness program nor P2SH is verified by
the plain scriptSig-then-scriptPubKey rule alone, provided that under WITNESS
the input's witness is empty. -/
theorem verifyScript_eq_verifyLegacy (flags : Flags) (ctx : SpendContext)
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (hprogram : witnessProgram? scriptPubKey = none)
    (hp2sh : isPayToScriptHash scriptPubKey = false)
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx scriptSig scriptPubKey witness =
      verifyLegacy flags (ctx.signatureChecker none none) scriptSig scriptPubKey := by
  unfold verifyScript verifyLegacy
  cases hv : verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig scriptPubKey with
  | error e => rfl
  | ok stack =>
    cases hw : flags.witness
    · simp [bind, Except.bind, hp2sh, Except.map]
    · simp [bind, Except.bind, hprogram, hp2sh, hwitness hw, Except.map]

/-- The key-hash script is not a witness program. -/
theorem witnessProgram?_keyHashScript (h : List UInt8) :
    witnessProgram? (payToWitnessKeyHashScript h) = none := by
  simp [witnessProgram?, payToWitnessKeyHashScript]

/-- A 20-byte key hash's key-hash script is not P2SH. -/
theorem isPayToScriptHash_keyHashScript {h : List UInt8} (hh : h.length = 20) :
    isPayToScriptHash (payToWitnessKeyHashScript h) = false := by
  simp [isPayToScriptHash, payToWitnessKeyHashScript, pushEncoding, hh]

end BtcLean.Script
