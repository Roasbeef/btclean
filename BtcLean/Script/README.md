# BtcLean/Script

The `Script` type: a Bitcoin Script program as it exists on the wire — raw,
CompactSize-length-prefixed bytes, type-distinct from anonymous byte strings
like witness items. `TxIn.scriptSig` and `TxOut.scriptPubKey` are `Script`s.

Checked claims:

- `instCodecScript`: the script codec satisfies round-trip and canonicality,
  inherited from the counted byte list.
- `Packed.instPackedCodecScript`: the packed encoder and decoder agree with
  the specification, inherited from the packed counted-list codec. Both
  instances live beside `Script` in `Script.lean`.

Keeping the program text raw is a protocol fact, not a simplification: Bitcoin
tokenizes a script only at execution time, and consensus never requires the
bytes to tokenize. Mainnet relies on this — most current coinbase scriptSigs
do not tokenize (pool tags whose bytes read as truncated pushes), and an
ordinary scriptPubKey with a truncated push can be created even though it fails
when evaluated. So
the wire layer accepts every byte string, and the execution layer can request
one token at a time.

Why it matters: scripts are where transaction validity ultimately gets decided.
Giving programs their own type now — with the protocol's real
syntax/execution boundary built in — is the anchor the script-language layer
attaches to without touching the serialization stack.

## Executed code separators

`CodeSeparator.executed` records the byte immediately after the last executed
separator and, in Tapscript, its opcode ordinal.
`executed_byteAfter` and `executed_tapPosition` specify each field. These
positions can differ whenever an earlier opcode pushes data. They determine
which script suffix or opcode position later signature checks commit to.
The first btcd VM proof connects this transition to the linked RISC-V
handler. [Rule](CodeSeparator.lean) · [Machine proof and replay](../../Verification/Btcd/ScriptVM/README.md)

## Reading a token

`Token.read` accepts an opcode and the remaining raw bytes. It parses direct
pushes and PUSHDATA1/2/4 with the wire codec's little-endian reader. A missing
length or short payload fails at that opcode. The VM decides when to request
another token, including when a Tapscript OP_SUCCESSx ends processing.

- `Token.read_consumes` proves the opcode survives the read, payload and suffix
  recover the original operand bytes, and the new suffix begins at exactly the
  token's byte size.
- `Token.read_progress` proves each successful read strictly shortens the
  script suffix, including a zero-byte push.

The tokenizer supplies the byte and ordinal coordinates used by signature
checks. Ten executable vectors cover push encodings and truncation.
[Token rules](Token.lean) · [Vectors](../../Tests/GoldenVectors.lean)

## Boolean stack items

`castToBool` evaluates a stack item as bytes. An all-zero item is false; an
otherwise zero item ending in `0x80` is negative zero and is also false. A
nonzero byte before the final position is true even if the final byte is
`0x80`. This rule is independent of btcd's stack implementation.

Checked claims:

- `castToBool_zero_cons`: a leading zero byte does not change the result.
- `castToBool_zeros` and `castToBool_negative_zero`: positive and negative zero
  are false at every prefix length.
- `castToBool_nonzero_prefix`: a nonzero byte before the final position is true.
- `castToBool_false_iff`: these are the only false encodings for any byte list.

Why it matters: conditional execution, `OP_VERIFY`, and the final stack
verdict all consume Script Boolean values. The surrounding VM still needs to
enforce version-specific minimal-if and clean-stack rules.
[Lean rule](Bool.lean) · [Vectors](../../Tests/GoldenVectors.lean) · [Bitcoin Core v28.0 reference](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L46-L63)

## Script numbers

Arithmetic opcodes read a stack item as a little-endian signed-magnitude
integer: the top bit of the last byte is the sign, and the empty string is
zero. `ScriptNum.encode` produces the one minimal encoding of each integer,
and `ScriptNum.read` applies the operand length limit and, when the active
rules demand it, the minimal-encoding test.

Checked claims:

- `ScriptNum.decode_encode`: decoding the minimal encoding of an integer
  returns that integer.
- `ScriptNum.isMinimal_iff_exists_encode` and
  `ScriptNum.encode_decode_of_isMinimal`: the minimal byte strings are exactly
  the encodings, and re-encoding a minimal string returns it unchanged.
- `ScriptNum.encode_length_le` and `ScriptNum.abs_decode_lt`: an integer fits
  in `k` bytes exactly when its magnitude is below `2 ^ (8 * k - 1)`.
- `ScriptNum.castToBool_eq_decide_decode_ne_zero`: a stack item is true
  exactly when it decodes to a nonzero number, for every byte string.
- `ScriptNum.read_eq_some_iff` and `ScriptNum.read_eq_none_iff`: a read
  succeeds exactly when the length limit and the requested minimality hold.

Why it matters: every arithmetic, comparison, lock-time and multisig-count
opcode goes through this decoding, and the 4-byte operand limit with 5-byte
results is where implementations have historically diverged.
[Lean rule](Num.lean) · [Vectors](../../Tests/ScriptNum.lean)

## Legacy and SegWit v0 signature hashes

A signature commits to a digest of the spending transaction, chosen by the
hash type that follows the signature. `Sighash.legacy` is the original
algorithm, including the removal of `OP_CODESEPARATOR` from the script code
and the value `01 00…00` returned when `SIGHASH_SINGLE` has no matching
output. `Sighash.witnessV0` is the BIP143 digest, which also commits to the
spent amount. `findAndDelete` removes a pattern at token boundaries, as the
legacy signature opcodes require.

Checked claims:

- `Sighash.legacy_eq_digest`, `Sighash.legacy_single_bug` and
  `Sighash.legacy_of_length_le_index`: the legacy result is the double
  SHA-256 of the stated preimage, except in the two cases that return one.
- `Sighash.witnessV0Preimage_eq`: the BIP143 preimage is the field sequence
  the BIP lists.
- `Sighash.legacy_eq_of_inputCommitments` and
  `Sighash.witnessV0_eq_of_inputCommitments`: neither digest depends on any
  input's scriptSig or witness.
- `Sighash.legacy_anyoneCanPay_eq`, `Sighash.legacy_none_eq`,
  `Sighash.legacy_single_eq` and their `witnessV0` counterparts: each hash
  type ignores exactly the inputs or outputs it is meant to leave unsigned.
- `Sighash.findAndDelete_of_not_infix` and
  `Sighash.findAndDelete_length_le`: deleting a pattern that never occurs
  changes nothing, and deletion never lengthens a script.

All 500 rows of Bitcoin Core's `sighash.json` (`v28.0`, run by `lake test`) and every worked example in
BIP143 agree with these definitions; twelve rows and the BIP143 examples are
kept as build-time checks. Core's random `sighash_test` is also reproduced
(`Tests/SighashRandom.lean`): `Sighash.legacy` equals a transcription of
Core's in-test reference `SignatureHashOld` on 50,000 draws made as Core's
`RandomTransaction` and `RandomScript` make them, from a seeded SplitMix64
generator rather than Core's own random draws (200 draws in the build, all
50,000 in `lake test`).

Why it matters: the digest is what a signature check verifies, so a spend
rule is only as exact as its signature hash.
[Legacy](Sighash/Legacy.lean) · [BIP143](Sighash/WitnessV0.lean) · [Vectors](../../Tests/Sighash.lean) · [BIP143 text](https://bips.dev/143/)

## Taproot signature message and script-path commitment

A Taproot output is a 32-byte key. A key-path spend signs the BIP341
signature message directly. A script-path spend reveals a script and a
control block, and the verifier recomputes the output key from the leaf
hash, the merkle path and the internal key. `Sighash.taproot` is the
signature message with the BIP342 extension for script paths, and
`Taproot.verifyScriptPath` is the commitment check.

Checked claims:

- `Sighash.Taproot.taproot_eq_some` and
  `Sighash.Taproot.taproot_eq_none_of_not_messageDefined`:
  the digest is the `TapSighash` tagged hash of the stated fields, and it is
  undefined exactly for an invalid hash type, `SIGHASH_SINGLE` without a
  matching output, a spent-output list of the wrong length, or an index
  that names no input.
- `Sighash.Taproot.taproot_anyoneCanPay_eq` and
  `Sighash.Taproot.taproot_none_eq`: the
  message ignores the other inputs under `ANYONECANPAY` and the outputs under
  `SIGHASH_NONE`.
- `Sighash.Taproot.taproot_eq_of_body_eq`: the digest depends on the
  transaction only through its witness-free body, for every hash type, so
  a transaction can be signed before its witnesses are attached.
- `Taproot.ControlBlock.parse_isSome_iff`: a control block parses exactly
  when its length is `33 + 32 m` for some `m ≤ 128`.
- `Taproot.verifyScriptPath_eq_true_iff`: the check accepts exactly when the
  tweaked internal key equals the output key with the parity the control
  block states.
- `Taproot.ControlBlock.parse_build` and
  `Taproot.ControlBlock.verifyScriptPath_build`
  (`Taproot/ControlBlockBuild.lean`): a control block built from a leaf
  version, the output key's parity, a 32-byte internal key and a merkle
  path of at most 128 elements of 32 bytes parses back to those fields, and
  the check accepts it whenever the internal key tweaked towards the root of
  the leaf and path is the output key with that parity.
- `Taproot.tapBranchHash_comm`: a branch hash does not depend on the order
  of its two children.
- `Taproot.verify_signWithNonce_tweakSecKey`: a BIP340 signature made with
  BIP341's tweaked secret key (`Taproot.tweakSecKey`) verifies under the
  output key `tweakPubKey` computes. `scriptCheck_keyPath_tweakSecKey`
  (`Spend/KeyPathSpend.lean`, below) composes it with the key-path spend
  rule and its signature hash.

Every entry of the BIP341 wallet test vectors agrees: leaf hashes, merkle
roots, tweaks, output keys, all twelve control blocks, and the signature
message, digest and published signature for each of the seven signed inputs.
Those vectors contain no annex and no script-path signature, so those two
branches are covered by the theorems only.

Why it matters: Taproot spends are decided by these two computations before
any script runs.
[Signature message](Sighash/Taproot.lean) · [Commitment](Taproot/) · [Vectors](../../Tests/Taproot.lean) · [BIP341](https://bips.dev/341/)

## The interpreter

`eval` runs one script against a stack and returns the final stack or an
error, one token at a time, with termination from `Token.read_progress`
rather than a step budget. It is written from Bitcoin Core's `EvalScript`
under the consensus flags (`evalWith` adds the policy flags; see below),
and it takes signature checking as a parameter: a `SignatureChecker` answers the ECDSA, Schnorr, lock-time and
sequence questions, so the signature hashes and curve checks plug in from
outside. As Core's `CheckSchnorrSignature` does, the Schnorr answer names a
failure with one of Core's three codes (`schnorrSigSize`,
`schnorrSigHashType`, `schnorrSig`), and a tapscript signature opcode fails
with that code. Stacks are lists with the top element first.

Checked claims:

- `Interpreter.eval_nil`: the empty script returns its input stack.
- `Interpreter.eval_of_length_gt`: before Tapscript, a script longer than
  10,000 bytes fails.
- `Interpreter.eval_stackCount_le`, `Interpreter.eval_fits` and
  `Interpreter.run_fits`: from a stack of at most 1,000 elements of at most
  520 bytes, every intermediate and final stack stays within both limits.
- `Interpreter.eval_directPush` and `Interpreter.eval_dup_drop`: a direct
  push appends exactly its data, and `OP_DUP OP_DROP` leaves a nonempty stack
  unchanged.
- `Interpreter.run_skipped` and `Interpreter.run_zero_if_endIf`: an
  unexecuted branch over ordinary opcodes changes nothing, and
  `OP_0 OP_IF … OP_ENDIF` skips its body.
- `eval_congr_queries`, `evalState_congr_queries` and `evalQueries_congr`:
  `evalQueries` lists, in order, the checker calls a run makes (a `Query`:
  ECDSA signature, key, script code and signature version; Schnorr
  signature, key and code-separator position; a lock time; a sequence).
  Two checkers that answer alike every query the run asks the first give
  the same result and are asked the same queries; they may differ on every
  other question. The per-layer forms are `checkSignature_congr`,
  `matchSignatures_congr`, `checkMultiSig_congr`, `execute_congr`,
  `step_congr` and `run_congr`. `Interpreter.eval_congr_checker`, agreement
  on every question, is the corollary.
- `run_evalStrategy` and `path_evalStrategy`: `evalStrategy` restates `eval`
  as a `Strategy` (a query tree, `Interpreter/Strategy.lean`), a computation
  that can reach the checker only by asking a query. Running it under a
  checker's answers equals `eval` under that checker, and its `path`, the
  questions it asks in order, equals `evalQueries`. The per-layer forms
  (`run_executeStrategy`, `path_executeStrategy`, `run_stepStrategy`,
  `path_stepStrategy`, `run_runStrategy`, `path_runStrategy` and the
  signature-opcode ones) carry the induction. So `evalQueries` is exactly
  the path of a strategy proved equal to `eval`. This is not a minimality
  claim: `OP_CHECKSIG OP_DROP` asks a query whose answer changes nothing,
  and the list still contains it.
  `Strategy.run_congr` and `Strategy.path_congr` are the generic form of the
  congruence: answer functions that agree on the questions one of them is
  asked give the same value and the same questions
  (`Strategy.run_bind`, `Strategy.path_bind`, `Strategy.run_translate` and
  `Strategy.path_translate` compose strategies).
- `verifyLegacy_congr_queries`, `verifyLegacyStacks_congr_queries` and
  `executeWitnessScript_congr_queries`: the same for the two spend steps
  that take a checker, the scriptSig-then-scriptPubKey rule and one witness
  script. The whole spend rule, `verifyScript` and `scriptCheck`, is
  covered in the next section (`verifyScript_congr_queries`).
- `Interpreter.matchSignatures_eq_ok_true_iff`: when no signature encoding
  check aborts it, the `OP_CHECKMULTISIG` walk succeeds exactly when the
  signatures verify, one for one and in order, under some subsequence of
  the keys; `Interpreter.matchSignatures_isOk`: it then never fails.
- `ConditionStack.ofList_cons`, `ConditionStack.popBack_ofList_cons`,
  `ConditionStack.toggleTop_ofList_cons`, `ConditionStack.allTrue_ofList`
  and `ConditionStack.isEmpty_ofList`: Core's compact `ConditionStack` (size
  and first false position) encodes the interpreter's list of open branches
  exactly, operation by operation.
- `Interpreter.step_pos`, `Interpreter.run_pos`,
  `evalState_opcodePosition_le` and `toNat_ofNat_opcodePosition`: each step
  advances the opcode position by one and consumes at least one byte, so
  the position never exceeds the script length and its 32-bit form does
  not wrap for a script shorter than `2 ^ 32` bytes.
- `Interpreter.run_eq_of_reflTransGen_runStep`,
  `Interpreter.opcodePosition_add_length_le_of_reflTransGen_runStep`,
  `Interpreter.opcodePosition_lt_of_reflTransGen_runStep`,
  `Interpreter.toNat_ofNat_opcodePosition_of_reflTransGen_runStep` and
  `Interpreter.step_codeSeparator_tapscript` (`Interpreter/RunStep.lean`):
  the same bound at every intermediate state of a run, successful or not.
  `RunStep` is one iteration of `run`; a state reached from the start of a
  script with a token still to execute has a position below the script
  length, and a tapscript `OP_CODESEPARATOR` executed there records
  `UInt32.ofNat` of that position.
- `CoreOpcode.ofByte_names`, `CoreOpcode.ofByte_isDisabled_iff_core`,
  `CoreOpcode.isOpSuccess_eq_core`, `CoreOpcode.ofByte_class_preTapscript`
  and `CoreOpcode.ofByte_class_tapscript`: for all 256 opcode bytes, the
  hand-written opcode table, disabled set and `OP_SUCCESS` set agree with
  tables parsed from Core v28.0 source by
  `Tests/ScriptSpend/generate_opcodes.py` (the `opcodetype` enum, the
  `DISABLED_OPCODE` test, `IsOpSuccess` and the `case` labels of the
  `EvalScript` switch), and each byte is exactly one of a push, a case
  label, disabled, `OP_SUCCESS` (tapscript) or `BAD_OPCODE`.

Of the 1,207 tests in Bitcoin Core's `script_tests.json`, 767 need only this
layer: no witness, no P2SH, no signature opcode and no policy flag. All 767
agree on both the verdict and Core's error name. The remaining entries wait
on the spend modes and a real signature checker; all 1,207 run through the
spend rule below.

Why it matters: this is the function a spend verdict is built from, and the
one the btcd engine proof will be stated against.
[Interpreter](Interpreter/) · [Vectors and harness](../../Tests/ScriptInterpreter/) · [Bitcoin Core v28.0 `EvalScript`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L406)

## Spend modes and the `ScriptCheck` value

`scriptCheck flags` is the per-input spend verdict: given the coins a
transaction spends, an input index and the transaction, it decides whether
that input satisfies the script of the output it spends. It instantiates the
`ScriptCheck` parameter the transaction rules take. `verifyScript` is Bitcoin
Core's `VerifyScript` under the consensus flags (`verifyScriptWith` and
`scriptCheckWith` add the policy flags; see below): the legacy rule, P2SH,
native and P2SH-wrapped SegWit v0, Taproot key and script paths with the
Tapscript success scan, and the upgrade paths for unknown witness versions
and leaf versions. `SpendContext.signatureChecker` connects the interpreter
to the three signature hashes, ECDSA and Schnorr verification, and the
lock-time and sequence checks.

Checked claims:

- `verifyScript_none` and `verifyScript_none_witness`: with every flag off,
  the verdict is the plain scriptSig-then-scriptPubKey rule and ignores the
  witness.
- `verifyScript_v0_wrongLength`: under the witness flag, a version 0 program
  that is neither 20 nor 32 bytes never verifies.
- `verifyWitnessProgram_upgradable` and `verifyScript_upgradable`: an unknown
  witness version succeeds for every witness, under Core's exact conditions,
  including that the program itself must be a true stack item.
- `verifyWitnessProgram_keyPath_eq_ok_iff`: a Taproot key-path spend succeeds
  exactly when the signature's hash type is valid and `Schnorr.verify`
  accepts the output key on the BIP341 digest.
- `verifyWitnessProgram_opSuccess`: a Tapscript leaf containing a success
  opcode succeeds for every witness that passes the commitment check.
- `verifyScript_eq_verifyTaproot`: spending `OP_1 <32-byte key>` with an
  empty scriptSig, under WITNESS and TAPROOT, is `verifyTaproot` on the
  witness, provided the key is a true stack item (Core runs the
  scriptPubKey before treating it as a witness program).
- `scriptCheck_keyPath_tweakSecKey` (`Spend/KeyPathSpend.lean`): under
  WITNESS and TAPROOT, an input with an empty scriptSig that spends
  `OP_1 <q>`, where `q` is the output key `tweakPubKey` gives for an
  internal secret key `d'` in `[1, n-1]` and a merkle root, passes
  `scriptCheck` when its witness is one element that the BIP341 hash-type
  rule splits into a hash type and a BIP340 signature, made with
  `tweakSecKey`, of the input's BIP341 signature hash for that hash type.
  `scriptCheck_keyPath_tweakSecKey_default` and `_explicit` are the 64-byte
  and 65-byte forms. Core's truth check on `q` is proved, not assumed
  (`castToBool_serializeXOnly`: secp256k1 has no point with `x = 0` or
  `x = 128`). `Tests/KeyPathSpend.lean` builds such spends, checks every
  hypothesis on them, and runs `scriptCheck` to success, and to failure for
  a flipped signature bit, a `0x00` explicit hash type, and a signature over
  another hash type's digest.
- `scriptCheck_singleKeyTapscript` and `scriptCheck_thresholdTapscript`
  (`Spend/ScriptPathSpend.lean`): the same for the script path. The
  spender builds the control block with `Taproot.ControlBlock.build`, and
  `Taproot.ControlBlock.verifyScriptPath_build` shows the commitment check
  accepts it against the output key `tweakPubKey` gives for the internal
  key and the root of the leaf and its merkle path (at most 128 elements
  of 32 bytes). An input spending `OP_1 <q>` through the leaf
  `<d⋅G> OP_CHECKSIG`, with the witness `[signature, script, control block]`
  and a BIP340 signature made with `d` over the BIP342 signature hash
  (tapleaf hash, key version 0, code-separator position `0xFFFFFFFF`, no
  annex), passes `scriptCheck`, in the 64-byte (`_default`) and 65-byte
  (`_explicit`) forms. The threshold version covers the leaf
  `<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD … <pk_n> OP_CHECKSIGADD <k>
  OP_NUMEQUAL` for any `n` up to 999, any `k` from 1 to 16 and any `k`
  signers, each with its own key and hash type. The BIP342 conditions are
  proved for these witnesses, not assumed: no `OP_SUCCESSx` in the script,
  no annex, the element and stack limits, the validation weight (at least
  64 witness bytes per signature against 50 spent per signature), and the
  single true element left at the end. `Tests/ScriptPathSpend.lean` builds
  two-leaf trees, checks every hypothesis on the finished transaction, and
  runs `scriptCheck` to success, and to failure for a flipped signature bit,
  a wrong parity bit, a wrong sibling hash, a wrong leaf version, and a
  wrong number of threshold signers.
- `scriptCheck_keyPath_tweakSecKey_annex` and
  `scriptCheck_singleKeyTapscript_annex` (`Spend/AnnexSpend.lean`): the
  key-path spend and the single-key script-path spend with a BIP341 annex
  (a last witness element starting with `0x50`) appended to the witness
  pass `scriptCheck` when the signature is made over the signature hash
  that commits to that annex. `stripAnnex_append_annex` shows stripping
  removes exactly the annex, and the tapscript validation weight, which
  counts the annex's bytes, still covers the one signature.
- `scriptCheck_thresholdTapscriptMinimal` (`Spend/ThresholdSpend.lean`):
  the threshold spend for any threshold `k` of at least 1, with `k` pushed
  as Core's script builder pushes a number (`Consensus.pushInt64`: `OP_k`
  up to 16, its minimal Script number bytes above). No upper bound on `k`
  is a hypothesis; exactly `k` of at most 999 signatures are present.
  `thresholdTapscriptMinimal_eq_thresholdTapscript` shows the script is
  `thresholdTapscript` for `k` from 1 to 16, so
  `scriptCheck_thresholdTapscript` is the special case.
- `scriptCheck_codeSeparatorTapscript` (`Spend/CodeSeparatorSpend.lean`):
  the script-path spend of the leaf `OP_CODESEPARATOR <d⋅G> OP_CHECKSIG`,
  which executes a code separator at opcode 0, passes `scriptCheck` when
  the signature is made with `d` over the BIP342 signature hash at
  code-separator position 0 (not `0xFFFFFFFF`).
  `scriptCheck_codeSeparatorPayToPubKey` and
  `scriptCheck_payToWitnessScriptHashCodeSeparator` are the legacy and
  witness v0 analogue, as a bare scriptPubKey and as a P2WSH witness
  script: the signature is made with `Ecdsa.sign` over the legacy or
  BIP143 signature hash whose script code is the script after the
  separator, `<pubkey> OP_CHECKSIG`.
- `verifyScript_eq_of_body_eq`, with
  `SpendContext.signatureChecker_eq_of_body_eq`: the verdict depends on the
  spending transaction only through its witness-free body.
- `SpendContext.signatureChecker_checkSchnorr` and
  `SpendContext.checkSchnorrSignature_error`: in tapscript the checker's
  Schnorr answer is the key path's `checkSchnorrSignature` under the leaf's
  BIP342 extension, and every failure keeps its Core name
  (`SCHNORR_SIG_SIZE`, `SCHNORR_SIG_HASHTYPE` or `SCHNORR_SIG`). Hand-written
  spends in `Tests/ScriptSpend.lean` check all three names on both paths.
- `scriptCheck_of_length_ne`: a coin list whose length differs from the
  input count is rejected.
- `verifyScript_congr_queries` and `scriptCheck_congr_queries`: the spend
  consults its transaction only through four checks (ECDSA; Schnorr under
  the annex and, in tapscript, the leaf's BIP342 extension, which the
  Taproot key path asks with no extension; lock time; sequence).
  `SpendChecker` is those four as one value, and `verifyScriptBy` and
  `scriptCheckBy` are the rule over any of them, equal by `rfl` to
  `verifyScript` and `scriptCheck` at the transaction's own checks
  (`verifyScript_eq_verifyScriptBy`, `scriptCheck_eq_scriptCheckBy`).
  `verifyScriptQueries` and `scriptCheckQueries` list, in order, the
  `SpendQuery` calls of every script run of the spend and the key-path
  Schnorr check, for every spend kind: bare, P2SH, P2WPKH, P2WSH, both
  P2SH-wrapped, the Taproot key path and tapscript leaves. The spend
  verdict and the script judgment equal those under any spend checker that
  answers alike every query the spend asks the transaction's checks. For two
  arbitrary spend checkers that agree on the queries the first is asked,
  `verifyScriptBy_congr_queries` and `scriptCheckBy_congr_queries` give the
  same verdict and `verifyScriptQueries_congr` and
  `scriptCheckQueries_congr` the same queries. Cases are in
  `Tests/ScriptSpendQueries.lean` (one spend of every kind).
- `run_verifyScriptStrategy`, `path_verifyScriptStrategy`,
  `run_scriptCheckStrategy` and `path_scriptCheckStrategy`:
  `verifyScriptStrategy` and `scriptCheckStrategy` restate the spend rule as
  a strategy over `SpendQuery` that can reach a spend checker only by
  asking. Under any spend checker, running it equals `verifyScriptBy` and
  `scriptCheckBy`, and its `path` equals `verifyScriptQueries` and
  `scriptCheckQueries`. At the transaction's own checks,
  `run_verifyScriptStrategy_spendChecker` and
  `run_scriptCheckStrategy_spendChecker` give `verifyScript` and
  `scriptCheck`. The per-step forms are in `Spend/SpendStrategy.lean`
  (`run_verifyTaprootStrategy`, `run_verifyWitnessProgramStrategy`,
  `run_verifyPayToScriptHashStrategy` and their `path_` versions, with
  `SpendQuery.run_liftStrategy` and `SpendQuery.path_liftStrategy` for the
  step from interpreter queries to spend queries). The limit is the same:
  each list is exactly the path of a strategy proved equal to the rule, not
  the smallest list that suffices, and an answer a script never uses is
  still asked.
- `findAndDelete_eq_sighash_findAndDelete` and
  `isValidSignatureEncoding_eq_der`: the interpreter's copies of pattern
  deletion and the BIP66 check equal the signature-hash and DER definitions
  on every input.

Agreement with Bitcoin Core v28.0 test data, every flag modelled (see the
next section for the flag-by-flag account): all 1,207 rows of
`script_tests.json` on both verdict and error name, all 120 rows of
`tx_valid.json` with Core's check that their flags are maximal, all 84
script-decided rows of `tx_invalid.json` with Core's check that their flags
are minimal (190 neighbouring flag sets in all), and 4,252 of 4,252 checks
over all 2,244 entries of `script_assets_test.json`, which cover Taproot
script paths, annexes and Tapscript signatures. The 9 `BADTX` rows of
`tx_invalid.json` fail `CheckTransaction`, a non-script rule, and are out of
scope. The asset checks run each entry at the two extreme flag combinations
of Core's rule; `verifyScript_mono` makes those decide the rule over all 64
consensus flag combinations, since every entry's own flags have WITNESS
imply P2SH (checked). The build keeps a 22-entry asset sample; the full
asset run takes about an hour and a half and is started by hand, as the test
file describes; `Tests/ScriptSpend/full-run.sh` runs it in parallel shards,
and its last run was on December 2, 2026
([record](../../Tests/README.md#the-full-script_assets_testjson-run)). Beyond the
fixed files, fresh dumps of Core's `feature_taproot.py` agree too: on
2026-12-02, 5,435 of 5,435 checks over 2,751 entries under each of three
new seeds, and seventeen historical mainnet spends verify under their heights'
flags ([differential runs](../../Tests/README.md#differential-runs-against-bitcoin-core)).
The 15 error codes that no Core data file names are measured against Core
itself: 36 spends (the 18 rows of `Tests/ScriptErrorCodes.lean`, their 9
controls, and the 9 Schnorr spends of `Tests/ScriptSpend.lean`) were run
through Core v28.0's own `VerifyScript`, and the Lean rule returns Core's
error name on all 36
([measurement](../../Tests/README.md#error-codes-no-core-data-file-names)).

Why it matters: this is the independent rule. A proof about an
implementation's script engine is a proof that it returns this verdict.
[Spend modes](Spend/) · [Vectors and full run](../../Tests/ScriptSpend/) · [Bitcoin Core v28.0 `VerifyScript`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L1967)

## The script rule of a block

`Spend/Block.lean` composes the block's flags with `scriptCheck`.
`connectBlockScriptsRule p height` is the `ConnectBlock` script rule for a
block at `height` under the flag parameters `p`, over the pair (coins spent
by each transaction, block): the generic block rule
(`Consensus/BlockScripts.lean`, `blockScriptsRule`) instantiated with
`scriptCheck` under `p.blockScriptFlags height` at the header's hash. The
coins each transaction spends and the height are inputs.

`BlockConnects` (`Consensus/ConnectBlock.lean`) applies the rule to the
coin lists of Core's running view, `UtxoSet.blockSpentCoinsCore?`, which
threads the set through the block's transactions in order, so a transaction
may spend an output created earlier in the same block; when a non-coinbase
input's coin is missing those lists do not exist and the block does not
connect.

Checked claims:

- `connectBlockScriptsRule_holds_iff`: the rule holds exactly when there is
  one coin list per transaction and, for every non-coinbase transaction paired
  with its coin list, every input index passes `scriptCheck` under the flags
  of the block's height and header hash.
- `mainnet_connectBlockScriptsRule_holds_iff_of_ne`: on mainnet, for a block
  whose hash is neither exception hash, this is the generic rule with
  `scriptCheck` under `heightFlags height`.
- `mainnet_connectBlockScriptsRule_holds_iff_of_segwit_le`: from height
  481,824 on, under the same hash condition, it is the generic rule with
  every consensus flag (`Flags.all`).
- `connectBlockScriptsRule_holds_of_forall_scriptCheck`: the direction of
  the iff that builds the rule from per-input results. Its per-input
  hypothesis, `scriptCheck flags coins i tx = true` under the block's flags,
  is the conclusion of every sign-then-spend theorem.
- `connectBlockScriptsRule_check_eq_false_of_length_ne`: a non-coinbase
  transaction with at least one input and a coin list of the wrong length
  fails the block.
- `SignedInput.scriptCheck` and
  `connectBlockScriptsRule_holds_of_forall_signedInput`
  (`Spend/SignedInput.lean`): `SignedInput flags coins i tx` is a
  disjunction of sixteen `Prop` definitions, one per sign-then-spend theorem
  (Taproot key path and single-key tapscript, each with and without an
  annex, the k-of-n tapscript for any `k ≥ 1`, the code-separator
  tapscript, P2PKH, P2WPKH, P2SH-P2WPKH, P2PK, bare code-separator P2PK,
  bare, P2SH, P2WSH and P2SH-P2WSH multisig, and P2WSH code-separator
  P2PK), each that theorem's hypotheses closed over its parameters. The
  k-of-n tapscript with `k ≤ 16` pushed as `OP_k` is covered through
  `SignedThresholdTapscript.signedThresholdTapscriptMinimal`: it is the
  same script as the minimal-push form. A signed input
  passes `scriptCheck`, and a block with one coin list per transaction
  whose every input of every non-coinbase transaction is `SignedInput`
  under the block's selected flags passes the rule. The flag conditions
  are inside the disjuncts: the Taproot forms need WITNESS and TAPROOT, the
  wrapped witness forms need WITNESS to imply P2SH. Outside the exceptions
  all three flags are on (`heightFlags_p2sh`, `_witness`, `_taproot`), and
  on mainnet WITNESS implies P2SH for every block
  (`mainnet_blockScriptFlags_p2sh_of_witness`). A block with an input of
  any other shape (a timelock or hash lock, any other tapscript) is outside
  the corollary.

The evidence is two mainnet blocks and one hand-built block. Block 170, with
its real spent coin, runs in the build on supplied coin lists and on the
coin lists of Core's running view (`Tests/BlockScripts.lean`), and a hand-built block there checks a spend of
an output created earlier in the same block. Block 769436, a 2022 block
whose 91 inputs include P2PKH, P2SH, P2WPKH, P2WSH and P2TR spends, runs
under `lake test` from a UTXO set built from the transactions it spends
from, each checked against its txid (`Tests/BlockScriptsFixture.lean`): it
passes, and fails when one coin's amount or scriptPubKey is changed. Its
height is not authenticated, and its coins are bound to its outpoints by
txid only. The link to btcd's `checkBlockScripts` is in the next section and
`Verification/Btcd/Blockchain/BlockScripts.lean`; the
flag parameters have no version-bits state or testnet and signet values.

Why it matters: this is the block-level script requirement as one rule that
the block fold can conjoin with the others. It shows which flags and which
coins a block's inputs are checked under.
[Block rule](Spend/Block.lean) · [Generic rule](../Consensus/BlockScripts.lean) · [Coin lists](../Consensus/BlockSpentCoins.lean) · [Block 170](../../Tests/BlockScripts.lean) · [Block 769436](../../Tests/BlockScriptsFixture.lean) · [Bitcoin Core v28.0 `ConnectBlock`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2659)

## Every script verification flag

Bitcoin Core v28.0 defines 21 script verification flags. Seven are soft
forks and so consensus (`P2SH`, `DERSIG`, `NULLDUMMY`,
`CHECKLOCKTIMEVERIFY`, `CHECKSEQUENCEVERIFY`, `WITNESS`, `TAPROOT`); fourteen
are relay policy. `VerifyFlag` names each with Core's bit and test-data
name, `VerifyFlags` is the whole flag word (`ofWord`/`toWord` decode and
encode Core's bits), and `PolicyFlags` holds the policy flags.
`evalWith`, `verifyScriptWith` and `scriptCheckWith` take the policy flags
as well as the consensus flags; the consensus definitions are unchanged.

Each policy flag, its Core error, and the `interpreter.cpp` lines it
follows (all v28.0):

| Flag | Rule | Core lines |
| --- | --- | --- |
| `STRICTENC` | DER signature with a defined hash type (`SIG_DER`, `SIG_HASHTYPE`); key 33 bytes `02`/`03` or 65 bytes `04` (`PUBKEYTYPE`) | 188-226 |
| `LOW_S` | DER signature with `S ≤ n/2` (`SIG_DER`, `SIG_HIGH_S`) | 172-186, 200-215 |
| `SIGPUSHONLY` | any scriptSig is push-only (`SIG_PUSHONLY`) | 1968-1970 |
| `MINIMALDATA` | executed pushes minimal (`MINIMALDATA`); numeric operands minimal (`UNKNOWN_ERROR`) | 431, 477-480, `CScriptNum` reads |
| `DISCOURAGE_UPGRADABLE_NOPS` | executed `OP_NOP1`, `OP_NOP4..10` fail | 594-600 |
| `CLEANSTACK` | exactly one final stack element after the P2SH step (`CLEANSTACK`) | 2056-2064 |
| `DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM` | unknown witness program fails, pay-to-anchor excepted | 1946-1953 |
| `MINIMALIF` | witness v0 `OP_IF` argument empty or `0x01` (`MINIMALIF`) | 620-626 |
| `NULLFAIL` | failed check needs empty signature(s) (`NULLFAIL`) | 340-341, 1182-1190 |
| `WITNESS_PUBKEYTYPE` | witness v0 keys compressed (`WITNESS_PUBKEYTYPE`) | 222-224 |
| `CONST_SCRIPTCODE` | legacy `OP_CODESEPARATOR` fails, even unexecuted (`OP_CODESEPARATOR`); a signature push found in the script code fails (`SIG_FINDANDDELETE`) | 326-330, 473-475, 1141-1148 |
| `DISCOURAGE_UPGRADABLE_TAPROOT_VERSION` | unknown leaf version fails | 1941-1943 |
| `DISCOURAGE_OP_SUCCESS` | `OP_SUCCESSx` fails | 1802-1806 |
| `DISCOURAGE_UPGRADABLE_PUBKEYTYPE` | tapscript key neither empty nor 32 bytes fails | 372-381 |

Checked claims:

- `evalWith_none`, `verifyScriptWith_none` and `scriptCheckWith_none`: with
  every policy flag off, each policy-aware definition is the consensus one,
  on every input.
- `evalWith_mono`: a script that succeeds under a flag set succeeds, with
  the same final stack, under every smaller flag set (the policy flags and
  the four consensus flags the interpreter reads).
- `verifyScriptWith_mono` and `scriptCheckWith_mono`: a spend that verifies
  under a flag set verifies under every smaller one with the same consensus
  flags or satisfying Core's flag assertions (WITNESS needs P2SH, CLEANSTACK
  needs P2SH and WITNESS). Without the assertion it is false, which is why
  Core asserts it.
- `verifyScriptWith_of_insert`: turning one policy flag on can only turn an
  accept into a reject; `verifyScript_of_verifyScriptWith`: whatever passes
  under policy passes under consensus.
- `verifyScript_mono` and `scriptCheck_mono`: the consensus rule is monotone
  in the consensus flags wherever WITNESS implies P2SH.
- `VerifyFlags.ofWord_toWord` and `VerifyFlags.toWord_ofWord`: the flag word
  decoder and encoder are inverse on Core's 21 bits.
- `checkMinimalPush_pushEncoding`: the push `CScript() << data` emits is
  minimal for data that is not a small number.

Every flag also has hand-written cases that fail with Core's error under
the flag and pass without it.

Why it matters: relay policy is where nodes diverge first. An exact policy
rule lets the Go-side theorems, which today assume the policy bits clear or
prove accept-only statements, be strengthened to exact statements under any
flag word.
[Flags](Interpreter/VerifyFlags.lean) · [Interpreter rules](Interpreter/PolicyStep.lean) · [Spend rules](Spend/PolicyVerifyScript.lean) · [Proofs](Spend/SoftFork.lean) · [Vectors](../../Tests/ScriptSpend.lean) · [Cases](../../Tests/ScriptPolicy.lean) · [Bitcoin Core v28.0 flags](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.h#L45-L149)

What remains: `toNat_ofNat_opcodePosition` bounds the
opcode position by the script length (so it cannot wrap for any script
shorter than `2 ^ 32` bytes), and `Consensus/IndexWidth.lean` ties both
counters to the block's size rules:
`Block.AllCheckTransaction.toNat_ofNat_inputIndex` (every input index of a
transaction passing `CheckTransaction` converts exactly) and
`Block.toNat_ofNat_opcodePosition_of_inputWitness` (a witness element of a
block within the weight limit is at most 4,000,000 bytes, so the position
after running it converts exactly). The script `verifyTaproot` runs is a
witness element (`Block.toNat_ofNat_opcodePosition_of_tapscript`), and the
position converts exactly at every intermediate step of the run, where a
tapscript `OP_CODESEPARATOR` records it
(`Interpreter.opcodePosition_lt_of_reflTransGen_runStep`,
`Interpreter.step_codeSeparator_tapscript`,
`Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep`).
The Lean-rule residuals are tracked in
[issue #20](https://github.com/Roasbeef/btclean/issues/20), and the ones on the
Go side in [issue #10](https://github.com/Roasbeef/btclean/issues/10).

Limits that mirror Core: the opcode position (`Interpreter/Step.lean`, line
156) and the Taproot input index (`Sighash/Taproot.lean`, line 144) are
converted with `UInt32.ofNat`, which truncates above `2 ^ 32`. Core stores both
as `uint32_t` (`opcode_pos` and `in_pos`), so the Lean rule behaves as Core
does. The consensus size limits make the range unreachable for the input
index; for the opcode position that is proved up to two gaps
(`Consensus/IndexWidth.lean`, above).

## Tapscript success opcodes

Once the Taproot commitment has been checked, BIP342 looks for a success
opcode at a token boundary. In the base leaf `50 4c`, opcode 80 succeeds
before the scanner reaches the truncated push. In `01 50 4c`, the first
token pushes the byte `50` as data. The scanner then reaches the truncated
push and reports a parsing error. [BIP342](https://bips.dev/342/)

- `OpSuccessScan.scan_eq_iff` characterizes each of the three outcomes for
  every byte list. A prefix of complete ordinary tokens leads to a success
  opcode, the end of the script, or a malformed token.
- `OpSuccessScan.scan_eq_found_iff` leaves every byte after the first
  success opcode unconstrained. The scan also visits tokens in branches that
  ordinary execution would skip.

The btcd helper returns a single Boolean. The caller still has to distinguish
ordinary execution, a parse failure, and the upgrade rules for other leaf
versions. [Lean rule](OpSuccess.lean) · [Machine proofs and cross-checks](../../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan)

## A proposed output type: a post-quantum base layer

The [Waystone and Wayscript rule](Pq/Wayscript/README.md) verifies native
P2MR inputs at witness version 2. Leaf `0xc2` runs the three concrete
signature verifiers and their four combinations. Its [cost comparison](Pq/Wayscript/Costs.md)
covers Hashstone and the earlier validation-cost model.

The [earlier Pq rule](Pq/README.md) models Delving Bitcoin topic 3338, an
output script `<version> <32-byte merkle root>` with no key path, whose
leaves are ECC leaves (P-521 signatures) or PQC leaves (P-521 and SHRINCS
signatures, by key type). The consensus rule above is unchanged. P-521 and
SHRINCS verification are parameters of the rule (`Rule.schemes`), with no
implementation and no axiom, and so are the witness version, the two
leaf-version bytes and the flag that disables ECC leaves. The leaf and
branch hashes, the signature hash and every opcode but the signature
opcodes are the consensus definitions, reused. The directory's README lists
every assumption the model makes where the proposal is silent.

- **The rule** (`verifyOutput`, `verifyScript` in `Pq/Spend.lean`):
  `verifyOutput_eq_ok_iff` characterizes an accepted spend, and
  `verifyScript_consensus` shows the rule only removes spends the consensus
  rule accepts.
- **The signature check** (`Pq/Checker.lean`):
  `verifySignature_eq_ok_iff`, with the key-type table of
  `Pq/SigScheme.lean`.
- **Disabling ECC leaves** (`Pq/Properties.lean`):
  `verifyOutput_ecc_of_eccDisabled`, `verifyOutput_disableEcc_of_ne`,
  `verifyOutput_of_disableEcc`.

## Proposed opcodes: an extended tapscript interpreter

**Proposals, not consensus.** [`Ext/`](Ext/README.md) is a separate rule
set modelling `OP_CAT` (BIP 347), `OP_CHECKSIGFROMSTACK` (BIP 348),
`OP_CHECKCONTRACTVERIFY` (BIP 443) and two selectors of the draft `OP_TX`,
as layertree's CCV0 covenant tier uses them. The consensus rule above is
unchanged and still treats their bytes as `OP_SUCCESSx`. The opcode bytes
are a parameter (`ExtOpcodes`); every other token is handed to
`Interpreter.step`; the pre-scan skips the enabled bytes; the leaf sees the
input's internal key and Merkle root; and BIP 443's transaction-wide amount
rule is a judgment (`ccvTxOk`) over every input's log of checks.

Checked claims:

- `xVerifyScript_none`, `xVerifyTaproot_none`, `xTxCheck_none` and the
  other `_none` theorems: with no opcode enabled the extended rule is the
  consensus rule; `xExecuteWitnessScript_eq_of_tokensInactive`: a script
  with no enabled token runs as under the consensus rule.
- `xstep_core`: a token that is not enabled is the consensus step, lifted;
  the step lemmas LeanScript's combinators use hold for the extended step.
- `ccvTxOk_iff_sequential`: the log-based amount rule equals BIP 443's
  sequential pseudocode in every input order.
- Hoare-style run lemmas for each opcode and each `OP_CHECKCONTRACTVERIFY`
  mode (`Ext/Run.lean`); `ccvSpk_eq_extract`: layertree's CCV commitment
  binds its state root and script tree up to an explicit collision.

Why it matters: a covenant built on proposed opcodes can be stated and
proved against those proposals without touching, or weakening, the
consensus rule every other theorem here is about.

## Signature-operation counting

Bitcoin limits how many signature checks a block can demand without running
any script: it counts signature opcodes in the scripts and caps the block's
total cost at 80,000 (`MAX_BLOCK_SIGOPS_COST`). `sigOpCount` is Core's
`GetSigOpCount` scan: `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` count 1;
`OP_CHECKMULTISIG(VERIFY)` counts the preceding `OP_1..OP_16` when the count
is accurate and 20 otherwise; the scan stops, keeping its count, at the first
truncated push. It reads tokens with the interpreter's `Token.read`, so
counting and execution agree on where every opcode is. On top of it,
`payToScriptHashSigOpCount` counts a P2SH redeem script (the last push of a
push-only scriptSig), `countWitnessSigOps` counts witness spends (P2WPKH 1,
P2WSH the witness script's accurate count, the nested forms through P2SH,
every other version 0), and `Tx.sigOpCost` is `GetTransactionSigOpCost`:
legacy count times 4, plus, for a non-coinbase transaction, the P2SH count
times 4 under P2SH and the witness count under WITNESS.

Checked claims:

- `sigOpCount_eq`: the count is the count of the opcodes of exactly the
  tokens `Token.readAll` yields before the first failed read;
  `sigOpCountFrom_of_read_none`: a failed read ends the scan.
- `sigOpCount_le_sigOpcodes`, `sigOpCount_le_length`: at most 20 per
  signature opcode read, so at most `20 * n` for a script of `n` bytes;
  `sigOpCount_accurate_le`: accurate is at most inaccurate;
  `sigOpCount_inaccurate_eq`: inaccurate is checksigs plus 20 per multisig.
- `sigOpCount_payToPubKeyHash`: P2PKH counts 1;
  `sigOpCount_multiSig_accurate` and `sigOpCount_multiSig_inaccurate`: bare
  k-of-n multisig counts `n` accurately and 20 inaccurately.
- `isPushOnly_eq_isSome` and the `payToScriptHashSigOpCount_of_*` theorems:
  the redeem-script count is the accurate count of the scriptSig's last push,
  0 for a scriptSig that is not push-only.
- `countWitnessSigOps_payToWitnessKeyHash`,
  `countWitnessSigOps_payToWitnessScriptHash`, `countWitnessSigOps_nested`,
  `countWitnessSigOps_of_version_ne_zero`, `countWitnessSigOps_taproot`,
  `countWitnessSigOps_of_witness_false`: the witness count of each spend
  type, 0 for taproot and future versions, 0 with WITNESS off;
  `sigOpCount_payToWitnessKeyHashScript`: P2WPKH's 1 is the accurate count
  of the script it runs.
- `sigOpCost_eq_inputs`, `sigOpCost_of_coinbase`, `sigOpCost_of_flags`,
  `legacy_le_sigOpCost`: the cost decomposes over inputs; a coinbase, and
  every transaction with P2SH and WITNESS off, costs 4 times its legacy
  count, and no transaction costs less;
  `inputSigOpCost_payToWitnessKeyHash`,
  `inputSigOpCost_payToWitnessScriptHash`, `inputSigOpCost_taproot`: a
  P2WPKH input adds 1, a P2WSH input its witness script's count, a taproot
  input 0.
- `blockSigOpCost_of_flags`, `legacySigOpCountRule_holds_of_blockSigOpCostWithinLimit`:
  Core's measures in the block rules of
  [`Consensus/BlockSigOps.lean`](../Consensus/BlockSigOps.lean); a block
  within the connect-time cost limit is within the context-free legacy limit.

Every check of Core's `sigopcount_tests.cpp` is a build-time vector, with the
same scripts and transaction shapes, as are block 170, the SegWit activation
coinbase and the first SegWit spend with the outputs they spend. A separate
Python transcription of Core's C++ gives the same value on every vector; on
the 1,866 transactions of block 481824, with their spent outputs, it agrees
with the `sigops` mempool.space reports for each one, and `lake test` checks
the block's legacy count (3,409) in Lean.

Two mechanisms bound signature checks, and they measure different things.
This count is static, per block, and taken before execution: it reads
opcodes, including unexecuted ones, and a taproot input contributes nothing
to it (`inputSigOpCost_taproot`). Tapscript instead has a dynamic, per-input
budget in the interpreter (BIP342): the validation weight starts at the
witness's serialized size plus 50 (`verifyTaproot`) and each executed
signature check with a non-empty signature spends 50, failing with
`TAPSCRIPT_VALIDATION_WEIGHT` below zero (`Interpreter/Signature.lean`). A
taproot spend is therefore bounded by its own witness size, not by the
block's sigop cost.

Why it matters: `bad-blk-sigops` is a consensus rejection independent of
every script verdict, so a block model without it accepts blocks Core
rejects. With the count stated against Core's tokenizer and its block rule
stated as a `Rule`, the block fold can carry it as one more conjunct.
[Count](SigOps/Count.lean) · [P2SH](SigOps/PayToScriptHash.lean) · [Witness](SigOps/Witness.lean) · [Transaction cost](SigOps/Transaction.lean) · [Templates](SigOps/Templates.lean) · [Block rules](SigOps/Block.lean) · [Vectors](../../Tests/SigOps.lean) · [Bitcoin Core v28.0 `GetSigOpCount`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/script.cpp#L159-L205) · [`GetTransactionSigOpCost`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L111-L162)

## Spending an unspendable output

`Spend/Unspendable.lean` proves that a spend of a coin whose scriptPubKey
`IsUnspendable()` fails `scriptCheck` under every flag set. Both cases fail
while evaluating the scriptPubKey, in `verifyScript`'s first step, before
the P2SH and witness-program dispatch, so no hypothesis about those
templates is needed: a script over 10,000 bytes fails the size check, and a
script beginning with `OP_RETURN` fails on its first opcode.

Checked claims:

- `Token.read_opReturn`, `eval_opReturn`, `eval_of_length_gt`,
  `eval_of_isUnspendable`: evaluation of an unspendable script fails.
- `verifyScript_of_isUnspendable`, `scriptCheck_of_isUnspendable`: the
  spend fails for every flag set, scriptSig and witness.

Why it matters: it is the fact behind Core keeping such outputs out of its
coin set (`Chainstate/Unspendable.lean`).

## ECDSA sign-then-spend completeness

These modules show that the standard ECDSA spends work: a signature made
with `Ecdsa.sign d k` over the signature hash Core computes for the input,
encoded as `Der.encode r s ++ [hashType]`, spends the standard output of
the public key of `d` through `scriptCheck`, the per-input judgment
`connectBlockScriptsRule` applies. Each theorem holds under every set of
consensus flags unless it says otherwise. BIP66 is met because
`Der.encode` is strict DER; LOW_S, STRICTENC, NULLFAIL and
WITNESS_PUBKEYTYPE are policy and are not in `Flags`, and the consensus
verifier normalises `s` itself, so no low-S twin is needed.
`Spend/EcdsaScripts.lean` holds the shared pieces: the encoding rule on
`Der.encode` (`checkSignatureEncoding_encode`), the checker's verdict on a
signature from `Ecdsa.sign` (`SpendContext.checkEcdsa_encode_sign`), running
push-only scripts (`eval_pushes`) and the key-hash script
(`eval_keyHashScript`), and `FindAndDelete` on it
(`findAndDelete_keyHashScript`).

Checked claims:

- `scriptCheck_payToPubKeyHash` (`Spend/P2pkhSpend.lean`): an input whose
  coin's scriptPubKey is `OP_DUP OP_HASH160 <HASH160(pubkey)>
  OP_EQUALVERIFY OP_CHECKSIG` for a key that parses to `d·G`, and whose
  scriptSig pushes `sig = Der.encode r s ++ [hashType]` and `pubkey`, with
  `(r, s) = Ecdsa.sign d k` of the legacy signature hash (the scriptPubKey
  as script code), passes `scriptCheck`. Two hypotheses remain: under
  WITNESS the input's witness is empty (Core's `WITNESS_UNEXPECTED`), and
  `sig` is not the key hash (otherwise legacy `FindAndDelete` would remove
  the push of the key hash from the script code before hashing). The
  SIGHASH_SINGLE case with no matching output needs nothing extra:
  `Sighash.legacy` returns the constant one there, and a signature over it
  passes. `_compressed` and `_uncompressed` take the SEC1 encodings of `d·G`
  for `d` in `[1, n-1]`.
- `scriptCheck_payToWitnessPubKeyHash` and
  `scriptCheck_payToScriptHashWitnessPubKeyHash` (`Spend/P2wpkhSpend.lean`):
  an input spending `OP_0 <HASH160(pubkey)>`, natively or inside the P2SH
  redeem script `OP_0 <HASH160(pubkey)>` pushed by the scriptSig, with the
  witness `<sig> <pubkey>` and `(r, s) = Ecdsa.sign d k` of the BIP143
  signature hash (the key-hash script as script code, the coin's value as
  amount), passes `scriptCheck`. Witness v0 has no `FindAndDelete`, so no
  hypothesis on the signature bytes is needed. Two remain: the key hash is
  true as a stack element (Core checks the top of the stack after the
  scriptPubKey, and after the redeem script, before it runs the program),
  and for the wrapped form WITNESS implies P2SH (with WITNESS on and P2SH
  off the wrapped witness is unexpected).
- `scriptCheck_payToPubKey` (`Spend/P2pkSpend.lean`): an input whose coin's
  scriptPubKey is `<pubkey> OP_CHECKSIG` for a key that parses to `d·G`,
  and whose scriptSig pushes `sig` with `(r, s) = Ecdsa.sign d k` of the
  legacy signature hash (the scriptPubKey as script code), passes
  `scriptCheck`, given an empty witness under WITNESS. Legacy
  `FindAndDelete` removes nothing without a hypothesis: the only token the
  push of `sig` could match is the push of the key, and a DER signature
  (first byte `0x30`) is never a SEC1 key (`encode_append_ne_of_parseSec1`).
  `_compressed` and `_uncompressed` as for P2PKH.
- `scriptCheck_multisig`, `scriptCheck_payToScriptHashMultisig` and
  `scriptCheck_payToWitnessScriptHashMultisig` (`Spend/MultisigSpend.lean`,
  with the interpreter lemmas in `Spend/MultisigScript.lean`): the general
  m-of-n spend of `OP_m <key_1> … <key_n> OP_n OP_CHECKMULTISIG` for
  `1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes, bare, inside P2SH, and inside
  P2WSH. The scriptSig (or witness) is `OP_0 <sig_1> … <sig_m>`, plus the
  script for P2SH and P2WSH, and the signatures are related to any sublist
  of the keys by `List.Forall₂ (EcdsaSigned digest)`: signature `j` is an
  `Ecdsa.sign` signature under the secret key of the `j`-th chosen key over
  the legacy (bare, P2SH) or BIP143 (P2WSH) signature hash with the script
  as script code. The walk is `matchSignatures_of_sublist`. The remaining
  hypotheses: the dummy is empty (NULLDUMMY); for bare and P2SH, the witness
  is empty under WITNESS and no signature is one of the keys (so legacy
  `FindAndDelete` removes nothing; a signature can never equal a key that
  parses); the P2SH redeem script fits the 520-byte push limit; and the
  P2WSH program, the script's SHA-256, is true as a stack element.
- `scriptCheck_payToScriptHashWitnessScriptHashMultisig`
  (`Spend/MultisigSpend.lean`): the same m-of-n spend with the P2WSH
  program `OP_0 <SHA256(script)>` as a P2SH redeem script. The scriptSig is
  the single push of the redeem script, the witness and the BIP143
  signature hash are those of P2WSH, and the coin's scriptPubKey is
  `OP_HASH160 <HASH160(redeem)> OP_EQUAL`. The hypotheses are the P2WSH
  ones plus WITNESS implies P2SH, as for wrapped P2WPKH. The P2WSH program
  check is shared as `verifyWitnessProgram_scriptHashMultisig`, which holds
  wrapped or not.

`Tests/P2pkhSpend.lean`, `Tests/P2wpkhSpend.lean`, `Tests/P2pkSpend.lean`
and `Tests/MultisigSpend.lean` build each spend, check every hypothesis on it as a Bool, and run
`scriptCheck` with every flag on and every flag off, including failing
mutations.

Why it matters: completeness is the half of a signature rule that soundness
proofs do not cover. A spend rule that rejected honest signatures would be
consistent with every unforgeability argument and still split the chain
from Core. These theorems tie the interpreter, the signature hashes, the DER
encoder and ECDSA together end to end for the outputs most coins sit in.

## The script rule of a block, item by item

`Spend/BlockItems.lean` restates the base script rule in the shape of
btcd's `checkBlockScripts`. It is the `scripts` conjunct of `BlockConnects`
when [Waystone](../Consensus/README.md#selecting-waystone) is inactive.
The proposed additional P2MR checks are outside the btcd proof.
The btcd validator builds one work item per
input whose outpoint index is not `0xffffffff`, for every transaction of
the block, coinbase included (`itemInputs tx`). Core skips a
coinbase-shaped transaction and checks every input of the others. A
coinbase-shaped transaction has no item, so the two agree on it; they agree
on any other transaction when none of its inputs has outpoint index
`0xffffffff` (`InputsIndexed`). That hypothesis does not follow from the
rule: such an input with a txid other than zero passes `CheckTransaction`,
and Core rejects it only because no coin exists at that outpoint.

Checked claims:

- `itemInputs_eq_nil_of_coinbase`, `itemInputs_eq_range`: a coinbase-shaped
  transaction has no item; a transaction with no input at index
  `0xffffffff` has an item for every input index.
- `connectBlockScriptsRule_holds_iff_items`: with one coin list per
  transaction and `InputsIndexed`, the rule holds exactly when every item
  of every transaction passes `scriptCheck` under the block's flags with
  its transaction's coin list.
- `scripts_iff_items`, `scripts_iff_items_of_blockSpentCoinsCore?_eq_some`:
  under `InputsIndexed`, the base script rule holds
  exactly when Core's coin lists exist and every item passes with them.

Why it matters: this is the Lean end of the link between Core's block
script rule and btcd's block validator. The Go-side theorem
`wpBlockScripts` (`Verification/Btcd/Blockchain/BlockScripts.lean`)
concludes a statement about every item the validator receives; this module
says when that statement is the conjunct.
