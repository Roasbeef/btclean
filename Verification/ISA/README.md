# Linked Script proofs

We want to prove that the two btcd binaries and the two Core binaries return
`BtcLean.Script.scriptCheck flags coins i tx` on the same input. The table below
names the four artifacts. The block proofs cover transaction finality on
all four targets and the original RV64 release.
[Spend.agree_empty](../../BtcLean/Impl/ISA/Spend/EmptyAgreement.lean)
proves a common rejection for two empty scripts.
[Spend.agree_zero](../../BtcLean/Impl/ISA/Spend/ZeroAgreement.lean)
proves a common rejection with an empty scriptSig and OP_0 in the
scriptPubKey. [Spend.agree_positive](../../BtcLean/Impl/ISA/Spend/PositiveAgreement.lean)
proves a common acceptance for the sixteen positive constants.
The following results cover one locking constant under
the flag and runtime conditions below. General Script agreement remains open.

| Linked verifier | OP_0 | OP_1 through OP_16 |
| --- | --- | --- |
| Core RV64 | [returns_zero](../../BtcLean/Impl/ISA/RV64/VerifyZeroSpend.lean) | [returns_positive](../../BtcLean/Impl/ISA/RV64/VerifyPositiveSpend.lean) |
| Core x86-64 | [returns_zero](../../BtcLean/Impl/ISA/X86/VerifyZeroSpend.lean) | [returns_positive](../../BtcLean/Impl/ISA/X86/VerifyPositiveSpend.lean) |
| btcd RV64 | [returns_zero](../../BtcLean/Impl/ISA/RV64/ExecuteZeroSpend.lean) | [returns_positive](../../BtcLean/Impl/ISA/RV64/ExecutePositiveSpend.lean) |
| btcd x86-64 | [returns_zero](../../BtcLean/Impl/ISA/X86/ExecuteZeroSpend.lean) | [returns_positive](../../BtcLean/Impl/ISA/X86/ExecutePositiveSpend.lean) |

The OP_0 agreement theorem takes a transaction, its ordered spent
coins and the selected index. Each target supplies its entry conditions
for the fields it reads. The Go constructors return engines and both
Execute calls return ErrEvalFalse. Both Core calls return zero and
write status two when given an error slot. The result retains all
four checked executions, including the individual runtime calls
and frame guarantees. The proof uses the same specification flags on
all four sides. OP_0 rejects for any witness and specification flags.
Each binary still has its own machine flag restrictions. The theorem
does not establish that every spend has a machine representation.
Replay with `lake build BtcLean.Impl.ISA.Spend.ZeroAgreement`.

[Spend.agree_zeroNops](../../BtcLean/Impl/ISA/Spend/ZeroNopsAgreement.lean)
proves the same four returns for OP_0 followed by one through 201
OP_NOPs. The scriptSig stays empty. The btcd proofs check the loop
in [RV64](../../BtcLean/Impl/ISA/RV64/ExecuteNops.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/ExecuteNops.lean) Execute.
Both require CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS off
and a disabled write barrier. The Core proofs on
[RV64](../../BtcLean/Impl/ISA/RV64/VerifyZeroNops.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/VerifyZeroNops.lean) require
SIGPUSHONLY and MINIMALDATA off. Both preserve the script, reader
and dispatch table across the first allocation. The result retains
all four checked runs for a single transaction, ordered coins,
index and set of specification flags. It assumes the individual
machine entries and runtime contracts. The proof ends at 201 NOPs.
Replay with `lake build BtcLean.Impl.ISA.Spend.ZeroNopsAgreement`.

[Spend.PushSequence](../../BtcLean/Impl/ISA/Spend/PushSequence.lean)
describes a script by successive reads of one to 520 bytes of
data. With at most 10,000 script bytes and 1,000 pushes, the
independent evaluator places the last item on top. For an empty
scriptSig, acceptance requires a true top item and no unexpected
witness. The empty sequence rejects. This specification supplies
the target for longer machine runs. Replay with
`lake build BtcLean.Impl.ISA.Spend.PushSequence`.

[Spend.PushExample.agree_four_sequence](../../BtcLean/Impl/ISA/Spend/SequenceWitness.lean)
supplies the four machine entries and all runtime responses for
`01 00 4c 01 01`. The second item reuses the reader and forces
the header array to grow from one slot to two. This example
requires neither a bulk move nor an insertion into a spare slot.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceWitness`.

[Spend.PushExample.agree_four](../../BtcLean/Impl/ISA/Spend/PairWitness.lean)
instantiates `Spend.agree_pair` for all four pins on the input below.
The two Core allocators keep the last header size in a private byte at
`0x90000000` to distinguish two otherwise identical one-byte requests.
The `allocatorWrites` proofs restrict the metadata update to header
allocations. The client cannot read or change the byte. A virtual
interval starting at `0x1000000` covers larger requests quantified by
the reader contracts. Neither machine uses it on this input.
Replay with `lake build BtcLean.Impl.ISA.Spend.PairWitness`.

[SequenceFixture.entry](../../BtcLean/Impl/ISA/Spend/SequenceFixture.lean)
places the locking bytes at `0x9000` above the caller stack. A
16 MiB pointer array starts at `0x1000000`. The selected slot
points to the input with a nil scriptSig. Other slots remain
unpopulated because neither constructor reads them on this path.
The [input count proof](../../BtcLean/Impl/ISA/Spend/SequenceBound.lean)
derives the layout bound from either the stripped transaction size
or membership in a block within the weight limit. Replay with
`lake build BtcLean.Impl.ISA.Spend.SequenceFixture BtcLean.Impl.ISA.Spend.SequenceBound`.

[SplitFixture.entryWith](../../BtcLean/Impl/ISA/Spend/TxFixture.lean)
preserves the selected fields and both script slices over arbitrary
caller memory. The [loader](../../BtcLean/Impl/ISA/Spend/TxOverlay.lean)
uses the supplied memory only in gaps between the listed segments.
A zero fallback recovers every byte of the earlier layouts.

[SplitFixture.entryIn](../../BtcLean/Impl/ISA/Spend/TxInstalled.lean)
uses the same installed-byte condition for the original and extended
callers. Installing the listed fields again leaves their memory
unchanged. The selector, both scripts, opcode table and pinned images
can therefore be read in either layout.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxInstalled`.

[Segment.Installed.subset](../../BtcLean/Impl/ISA/Spend/TxSubset.lean)
recovers every ordered sublayout of an installed image. Adding
nonoverlapping helpers retains the selected input, scripts and earlier
linked bytes at their original addresses.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxSubset`.

[TxCopy.outputWrites_byte](../../BtcLean/Impl/ISA/Spend/TxCopyOutputMemory.lean)
recovers all 32 bytes of a copied output record from four original words.
The script pointer is the last store. Reads outside the record stay
unchanged. Each machine proof supplies the original loads and later
stores and separately checks the pointer-table publication.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopyOutputMemory`.

[TxCopy.body_signing](../../BtcLean/Impl/ISA/Spend/TxCopyBody.lean)
reads the two measured slices, version and lock time. The endpoint
reads ignore the four bytes of padding after each field.
`TxCopy.body_preimage` and `TxCopy.body_digest` use that body
and the saved four-byte method to compute the independent legacy
preimage and digest. These statements concern the Lean codec.
Each client proof must supply the memory and check serialization.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopyBody`.

[SerializerWord.read64](../../BtcLean/Impl/ISA/SerializerAmount.lean)
relates the eight-byte SHA argument to the independently encoded
amount. The result applies to any stored word, including the all-ones
value in an earlier blank output under SINGLE.

[TxCopy.OutputPass.indexed](../../BtcLean/Impl/ISA/Spend/TxCopyOutputIndexed.lean)
recovers each amount, script length, capacity and payload from
the edited output table. SINGLE can shorten the output vector
and blank the scripts before the selected row. It never changes
the order of the table slots. An empty slice requires no slot read.

[TxCopy.InputPass.indexed](../../BtcLean/Impl/ISA/Spend/TxCopyIndexed.lean)
ties a measured slot to its original transaction row and the edited
input. The singleton ANYONECANPAY slice starts at the selected row.
The full slice starts at row zero. In both cases, `TxCopy.Indexed.fields`
reads the outpoint, script length, script bytes and sequence from
the same record. This is a memory identity for use at serializer calls.

[TxCopy.InputPass.keyHash](../../BtcLean/Impl/ISA/Spend/TxCopySigning.lean)
reads the input table after script and sequence replacement. The
[initial view](../../BtcLean/Impl/ISA/Spend/TxCopyScripts.lean) comes
from the original transaction and its copied records. Each
[update](../../BtcLean/Impl/ISA/Spend/TxCopyEdit.lean) requires the
written fields and a frame proof for that row. A four-byte script
retains capacity 25. The selected sequence survives NONE and SINGLE,
and ANYONECANPAY reads just the selected slot. The transaction codec
then gives the exact input portion of the legacy preimage. The machine
proofs must supply the writes, selected script bytes and final header.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopySigning`.

[LegacyInputs.encode_signing](../../BtcLean/Impl/ISA/Spend/LegacyInputBytes.lean)
compares the transaction codec with the independent legacy input
serializer. The [copy model](../../BtcLean/Impl/ISA/Spend/LegacyInputs.lean)
updates by position even when input records coincide. For NONE and
SINGLE the unsigned positions get sequence zero. ANYONECANPAY keeps
the selected record alone. Both key-hash programs satisfy the script
premise. This proves the data transformation separately from its
execution in either client.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyInputBytes`.

[ScriptCrypto.verify](../../BtcLean/Impl/ISA/Spend/ScriptCrypto.lean)
models clear-flags ECDSA verification over the key, DER prefix and
digest in the received slices. The caller must establish each read,
the linked entry and the effects of the return separately.

[LegacyVerifier.At.after](../../BtcLean/Impl/ISA/Spend/LegacyVerifierFrame.lean)
retains the selected index, method and all four verifier slices across
a disjoint call frame. The caller supplies the transaction view in
the resulting memory, including both nested tables.

[TxRead.readBody](../../BtcLean/Impl/ISA/Spend/TxRead.lean)
decodes the stripped transaction in memory, including every input
and output script. [LegacyVerifier.At.agrees](../../BtcLean/Impl/ISA/Spend/LegacyVerifier.lean)
uses the full signature for FindAndDelete, its shorter prefix for DER
and the stored hash type for the legacy digest. For a matching P2PKH
commitment and clear flags the Script result equals ECDSA verification
over these arguments. This is a statement about the data in the
receiver. It does not execute a client signature verifier.

[TxFixture.bodyAt](../../BtcLean/Impl/ISA/Spend/TxBodyAt.lean) adds
a [stripped transaction](../../BtcLean/Impl/ISA/Spend/TxLayout.lean)
in those gaps. The input table at `0x1000000` directs only the selected
index to `0x4000`. Its script stays at `0xc000`. Other input scripts and
all output scripts occupy separate byte pools. The proof reads every
pointer and nested field, with nil witness slices, from the retained
caller bytes. [BodyAt.moved](../../BtcLean/Impl/ISA/Spend/TxView.lean)
requires the eight copied header words in that same memory. This is a
layout proof. Applying it after execution still requires proving that
the three data regions survived and that the engine copied the words.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxBodyAt`.

[SplitFixture.entry](../../BtcLean/Impl/ISA/Spend/SplitFixture.lean)
uses the same pointer array for a nonempty scriptSig. The selected
input holds a Go slice pointing to `0xc000`. The locking script at
`0x9000` comes from the spent output. Each slice contains one
complete push of 1 to 520 bytes, with its own length and capacity.
Only the selected input slot is populated. The fixture represents
what the constructor reads from that input.

The [RV64 caller](../../BtcLean/Impl/ISA/RV64/EngineWitnessSplit.lean)
and [x86-64 caller](../../BtcLean/Impl/ISA/X86/EngineWitnessSplit.lean)
pass zero flags and use their existing deterministic Go responders.
Each responder allocates the engine, the script pair and both stacks.
At the end of each script, `DropN` requests an error conversion for
the empty alternate stack. Step ignores both errors.

The switch preserves the unlocking item and starts the locking
script at byte zero. Execute pops the locking item and returns nil
or requests the separate `ErrEvalFalse` conversion before returning
the error.

[SplitFixture.agree_four_of_weight](../../BtcLean/Impl/ISA/Spend/SplitFour.lean)
derives all four linked returns from the selected input and its
spent coin. Each script contains a single nonempty data push
of 1 to 520 bytes. Flags are clear. The locking item determines
the verdict. The input count bound follows from block weight.
The [closed examples](../../BtcLean/Impl/ISA/Spend/SplitBoundary.lean)
exercise all four length encodings. A false unlocking item followed
by one accepts. One followed by 520-byte negative zero rejects.
Both select input two of three, counting from zero.
Replay with `lake build BtcLean.Impl.ISA.Spend.SplitBoundary`.

[SplitFixture.agree](../../BtcLean/Impl/ISA/Spend/SplitSpends.lean)
proves both returns agree with `scriptCheck` for any selected input
among at most `2^21` inputs. Only the locking payload determines the
verdict, including for negative zero. `agree_of_weight` derives the
count bound from membership in a block within the weight limit.
Replay with `lake build BtcLean.Impl.ISA.Spend.SplitSpends`.

[RV64.EngineWitness.Sequence.agrees](../../BtcLean/Impl/ISA/RV64/EngineWitnessSequence.lean)
constructs the entry and discharges the allocator and conversion
requests on RV64 with verification flags off. The same stack has
room to publish the first excess item before
[returning error 16](../../BtcLean/Impl/ISA/RV64/EngineWitnessSequenceLimit.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessSequenceLimit`.

[X86.EngineWitness.Sequence.agrees](../../BtcLean/Impl/ISA/X86/EngineWitnessSequence.lean)
constructs the entry and discharges the allocator and conversion
requests on x86-64 with verification flags off. The same stack has
room to publish the first excess item before
[returning error 16](../../BtcLean/Impl/ISA/X86/EngineWitnessSequenceLimit.lean).
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessSequenceLimit`.

[The shared witness fields](../../BtcLean/Impl/ISA/Spend/SequenceWitnessFields.lean)
add the selected input's item count at `0x4048`.
The [weight bound](../../BtcLean/Impl/ISA/Spend/SequenceWitnessBound.lean)
ensures that even a list of empty items fits a nonnegative
64-bit Go length. This path reads the count alone.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceWitnessBound`.

The [RV64 witness caller](../../BtcLean/Impl/ISA/RV64/EngineWitnessSequenceWit.lean)
passes `0x1001` and uses the linked witness helper. An empty
witness permits execution. Otherwise NewEngine returns the
unexpected witness error. The proof checks the error header
needed for the verdict and makes no claim about its message.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWit`.

The [x86-64 witness caller](../../BtcLean/Impl/ISA/X86/EngineWitnessSequenceWit.lean)
passes `0x1001` and uses the linked witness helper. An empty
witness permits execution. Otherwise NewEngine returns the
unexpected witness error. The proof checks the error header
needed for the verdict and makes no claim about its message.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessSequenceWit`.

[SequenceFixture.agree_of_weight](../../BtcLean/Impl/ISA/Spend/SequenceSpends.lean)
derives both linked btcd returns without assumptions about the
machine state or responses. It covers the empty scriptSig and
1 to 1,001 nonempty pushes of at most 520 bytes in a locking script
of at most 10,000 bytes. All flag bits are zero. The last payload
decides the verdict through depth 1,000. The next push rejects.
This covers the input fields read on these paths. It does not
construct the full Go transaction or verify other spend forms.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceSpends`.

[The witness-enabled four-way proof](../../BtcLean/Impl/ISA/Spend/SequenceWitnessFour.lean)
uses the same locking pushes and empty scriptSig with WITNESS
and P2SH enabled. Acceptance requires at most 1,000 pushes,
a true top and an empty witness. A nonempty witness stops
btcd in NewEngine. Core can first return a script error.
The theorem equates the verdicts, allowing different errors.
It covers unexpected witness data on a non-witness script.
It does not execute a native or nested witness program.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceWitnessFour`.

[SequenceFixture.agree_four_of_weight](../../BtcLean/Impl/ISA/Spend/SequenceFour.lean)
supplies all four runs for this domain. The caller provides
the ordered coins, selected input and locking script, a valid
push parse and the size bounds. Membership in a block within
the weight limit gives the input count bound. The theorem
constructs the machine states and deterministic service replies.
It checks the client instructions around those replies. It does
not prove the host runtimes or the entire Script language.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceFour`.

The [boundary cases](../../BtcLean/Impl/ISA/Spend/SequenceBoundary.lean)
select the last of three inputs. All four machines accept a
10,000-byte script with 1,000 nine-byte pushes and reject
1,001 true pushes. They also reject a 520-byte negative zero
after one-byte and two-byte payloads. These are instances of
the indexed theorem with no remaining hypotheses.
Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceBoundary`.

[Spend.PushSequence.keySpace](../../BtcLean/Impl/ISA/Spend/KeySpace.lean)
bounds the second payload by its measured slice capacity. The
first push and the second header consume all earlier bytes,
including any explicit push length. The remaining bytes equal
the key length. Each caller still establishes the measured header.

[Spend.PushSequence.signaturePrefix](../../BtcLean/Impl/ISA/Spend/SignatureSpace.lean)
bounds the shortened signature by the capacity of the first data
slice. This follows from the encoded sizes of the two pushes, even
when the first push contains only the hash-type byte.

[Spend.keyHashParses](../../BtcLean/Impl/ISA/Spend/KeyHash.lean)
checks the standard P2PKH script with the independent tokenizer.
The 20-byte hash is one payload even if its bytes look like opcodes.
Two unlocking pushes of up to 520 bytes each cost at most 1,050
bytes including both length fields. These bounds require no
assumption about signature or key validity.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHash`.

[LegacySigning.preimage](../../BtcLean/Impl/ISA/Spend/LegacySigning.lean)
encodes the modified transaction and appends the complete four-byte
hash type. NONE has no outputs. In-range SINGLE blanks every earlier
output and retains the selected one. Other modes preserve the full
output list. The digest agrees with the independent legacy signing
definition for either key-hash script. This is a theorem about the
data transformation. The checked client paths must still construct
these records and serialize them.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySigning`.

[TxCopy.Prefix.next](../../BtcLean/Impl/ISA/Spend/TxCopyPrefix.lean)
checks how a byte-for-byte record copy and publication of its
address extend the destination vector. Earlier slots and records
survive both writes. The [record reads](../../BtcLean/Impl/ISA/Spend/TxCopyFields.lean)
recover all transaction fields, including the original script pointer
and length. These facts relate two memories. The client proofs still
have to supply the actual writes and preserve the script bytes.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopyView`.

[BodyAt.sameHeader](../../BtcLean/Impl/ISA/Spend/TxCopyHeader.lean)
compares each of the eight original header words, including both slice
capacities, across two memories representing the same transaction.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopyHeader`.

[TxCopy.OutputPass.encode](../../BtcLean/Impl/ISA/Spend/TxCopyOutputSigning.lean)
reads an edited output vector from actual table slots and script
bytes. Each [framed blank](../../BtcLean/Impl/ISA/Spend/TxCopyOutputs.lean)
sets one record to minus one with a nil script. SINGLE retains the
selected output after that prefix. NONE needs only a zero length.
All other modes retain the complete original vector. This memory
lemma requires the client proofs to supply the edits and the slice
length. Missing-output SINGLE takes the earlier exceptional path.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxCopyOutputSigning`.

[Spend.signatureHeader_eq](../../BtcLean/Impl/ISA/Spend/SignaturePush.lean)
gives both architectures the same header for `Script.pushEncoding`.
The length alone selects a direct push through 75 bytes, PUSHDATA1
through 255, or PUSHDATA2 with a little-endian length through 520.
The parser recovers the full signature including its hash type.
This is a property of the independent Script encoding.
Replay with `lake build BtcLean.Impl.ISA.Spend.SignaturePush`.

The [OP_DUP rule](../../BtcLean/Impl/ISA/Spend/Dup.lean) uses the
independent evaluator for a one-byte locking script. Given up to
1,000 complete nonempty unlocking pushes in at most 10,000 bytes,
the empty stack fails for lack of an item. A full stack fails when
the copy raises the depth to 1,001. For depths 1 through 999,
the original top decides, subject to the unexpected witness rule.
Replay with `lake build BtcLean.Impl.ISA.Spend.Dup`.

[Spend.KeyHashFixture.xReject_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashRejectX86.lean)
takes the same selected input, spent output and two complete pushes
through the independent Script check and the linked x86-64 btcd run.
For unequal hashes the checked Execute caller sees a non-nil interface,
code 21 and the complete message. Weight supplies the input count
bound. Both scripts and zero flags are read from the same concrete
entry. The linked path uses explicit runtime and hash method replies.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashRejectX86`.

The [four signature entries](../../BtcLean/Impl/ISA/Spend/KeyHashSignatures.lean)
use one matching P2PKH spend with clear flags and two nonempty pushes.
Both btcd parsers receive the original slices and the selected transaction.
Both Core helpers receive the two original vectors. The Core checker still
needs to be related to this transaction.
The [independent verdict](../../BtcLean/Impl/ISA/Spend/KeyHashVerdict.lean)
retains the legacy `FindAndDelete` rule, including signatures equal to the
commitment. It uses the last byte as the hash type and passes the remaining
bytes to the lax DER parser. The signed and malformed cases prove true and
false respectively for `scriptCheck`. The machine proofs reach the four
calls. They leave the signature results and subsequent returns open.
[A failed parse](../../BtcLean/Impl/ISA/Spend/KeyHashFailedParse.lean)
rules out the independent signature check for any digest. This includes
a key that cannot be decoded and a DER body whose decoded scalars
lie outside the valid range. The selected spend fails even when the
key hash matches.
The [script code](../../BtcLean/Impl/ISA/Spend/KeyHashCode.lean)
loses the hash push exactly when the full signature equals the 20-byte
commitment. Longer signatures leave all 25 bytes intact.
The [token comparison proof](../../BtcLean/Impl/ISA/Spend/KeyHashDeletion.lean)
derives offsets 0, 1, 2, 23 and 24 from the independent reader.
A push inside the 20-byte commitment can never start a match.
At offset 2 an exact match removes 21 bytes and joins the first
two opcodes to the final two. The examples check an embedded push,
an exact match and a signature that differs only in its last byte.
[Legacy serialization](../../BtcLean/Impl/ISA/Spend/KeyHashCodeBytes.lean)
keeps any `0xab` bytes inside a retained commitment as data.
The [cursor proof](../../BtcLean/Impl/ISA/Spend/KeyHashTokens.lean)
checks that after deletion the reader starts at offsets 0, 1, 2 and 3.
With the push intact it starts at offsets 0, 1, 2, 23 and 24.
`SeparatorFree.unchanged` proves the legacy separator filter copies
the entire traversed suffix. Each step requires a successful read,
so a malformed push cannot count as the end of the script.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashTokens`.
The [boundary cases](../../BtcLean/Impl/ISA/Spend/KeyHashBoundary.lean)
include keys of length one and 520 on the third input. Both hash correctly
and have invalid SEC1 lengths.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four legacy digest returns](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySingleFour.lean)
use the same selected input, spent coin, two pushes and hash type.
With clear flags, a matching key, successful SEC1 and signature parses,
and no matching output at the SINGLE index, both btcd signing calls and
both Core hash calls reach their callers. `SingleDigests.one` exhibits the
checked calls and reads byte 1 followed by 31 zero bytes from both Go
slices and both Core result buffers. The two expected Core signature
checks read the returned digest and the original operands.

The [signed example](../../BtcLean/Impl/ISA/Spend/LegacyHashParsedSignature.lean)
uses the third input of a transaction with one output, the public test
scalar and nonce one, and hash type `0x83`. The block supplies the weight
bound only. The independent signing rule proves that `scriptCheck` accepts.
The [signature readback](../../BtcLean/Impl/ISA/Spend/LegacyHashSignedPair.lean)
exposes two 32-byte integers without leading zeros. For this input the
SEC1 parser, compact parser, normalization and ECDSA contracts admit
matching replies with verification code one. For any such parsed key
and in-range pair, [the composition proof](../../BtcLean/Impl/ISA/Core/SecpReadback.lean)
forces the independent ECDSA result from the two objects and 32-byte
digest at verification. The representation must distinguish points on
the curve and in-range scalar pairs, and encode the zero pair as zeros.
The contracts concern the crypto calls only. Callers must still prove
the object bytes, digest, permissions and control flow at those calls.

[The lax parser](../../BtcLean/Impl/ISA/Core/SecpLaxFields.lean)
recovers the exact sequence length bytes, INTEGER lengths, zero
padding and ignored suffix from a successful `Der.parseLax`.
Both significant parts can be empty. A length in long form can
carry up to three significant digits. [The compact fields](../../BtcLean/Impl/ISA/Core/SecpLaxResult.lean)
represent the same scalars even when overflow clears both fields.
[The service result](../../BtcLean/Impl/ISA/Core/SecpLaxReadback.lean)
agrees with the original encoding under faithful key and signature
objects. Failed parsing always rejects. This shared result leaves
the measured parser branches to the two Core instruction proofs.
Replay with `lake build BtcLean.Impl.ISA.Core.SecpLaxReadback`.

[Every strict DER encoding](../../BtcLean/Impl/ISA/Core/SecpStrictFields.lean)
supplies its two payloads without a scalar-validity premise. An
integer exceeding 32 significant bytes necessarily exceeds the
group order. A range failure [clears both compact fields](../../BtcLean/Impl/ISA/Core/SecpStrictResult.lean).
An original zero integer fits its slot, yet ECDSA rejects it.
[The shared readback](../../BtcLean/Impl/ISA/Core/SecpStrictReadback.lean)
relates matching responses on the retained pair to the original
DER. The linked caller must establish the request data, control
flow and any additional compact invocation.
Replay with `lake build BtcLean.Impl.ISA.Core.SecpStrictReadback`.

[Short-form encoding](../../BtcLean/Impl/ISA/Core/SecpShortPair.lean)
separates the leading zeros in each INTEGER from its significant
bytes. Right alignment in a 32-byte slot preserves the value.
[The coverage proof](../../BtcLean/Impl/ISA/Spend/KeyHashShortFields.lean)
derives those bounds for every strict signature that passes the
independent parser. The compact objects determine the verification
result on the [original bytes](../../BtcLean/Impl/ISA/Core/SecpShortReadback.lean).
These are independent byte and object facts. Each linked parser
still needs to establish its reads, copies and call arguments.

[Two more examples](../../BtcLean/Impl/ISA/Spend/LegacyHashShort.lean)
vary the scalar lengths while preserving the full 172-byte signing
preimage. The high-S partner uses one sign byte and a 72-byte
signature including the method. The pair of ones fits in nine bytes.
[Both parse](../../BtcLean/Impl/ISA/Spend/LegacyHashShortFields.lean).
The [Script check](../../BtcLean/Impl/ISA/Spend/LegacyHashShortVerdict.lean)
accepts the first with clear flags and rejects the second at ECDSA.
These statements check the independent verdicts. The linked parsers
also have to establish the exact bytes of both compact fields.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashShortVerdict`.

[Four strict DER signatures](../../BtcLean/Impl/ISA/Spend/LegacyHashBadScalar.lean)
preserve the same 172-byte signing message. Both zero INTEGERs have
one byte. The group order uses one sign byte and 32 significant
bytes. The remaining two cases put a 33-byte significant value
in either position. The [field checks](../../BtcLean/Impl/ISA/Spend/LegacyHashBadFields.lean)
retain the generator key, coin and digest. The
[Script verdicts](../../BtcLean/Impl/ISA/Spend/LegacyHashBadVerdict.lean)
are false in all four cases. These are independent spend results
before invoking either linked parser.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashBadVerdict`.

[The signed transaction template](../../BtcLean/Impl/ISA/Spend/LegacyHashModeSource.lean)
has three inputs and four outputs. Its public test key and nonce
are both one. The selected index is two, so SINGLE has two blank
outputs, the selected amount and script, and no fourth output.
[The signing proof](../../BtcLean/Impl/ISA/Spend/LegacyHashModeFields.lean)
checks each encoded signature against the actual transaction. These
are independent Script results before the binary proofs.

| Last byte | Message bytes | Checked signatures |
| --- | ---: | --- |
| 0x00, 0x01 | 202, 202 | [Fallback and ALL](../../BtcLean/Impl/ISA/Spend/LegacyHashModeBase.lean) |
| 0x02, 0x03 | 162, 190 | [NONE and SINGLE](../../BtcLean/Impl/ISA/Spend/LegacyHashModeSelected.lean) |
| 0x81, 0x82 | 120, 80 | [ALL and NONE with ANYONECANPAY](../../BtcLean/Impl/ISA/Spend/LegacyHashModeIsolated.lean) |
| 0x83, 0xff | 108, 120 | [SINGLE and fallback with ANYONECANPAY](../../BtcLean/Impl/ISA/Spend/LegacyHashModeHigh.lean) |

[The block proof](../../BtcLean/Impl/ISA/Spend/LegacyHashModeBlocks.lean)
uses the SHA-256 append law at each 64-byte boundary. Lean checks
every initial state, next state and final hash by reduction. Replay
with `lake build BtcLean.Impl.ISA.Spend.LegacyHashMode{Base,Selected,Isolated,High}`.

[The P2PKH flag rule](../../BtcLean/Impl/ISA/Spend/KeyHashFlags.lean)
holds for every flag record on the independent Script side. With
two complete nonempty data pushes and an ordered spent coin list,
a mismatching key fails before the signature is examined. When
the key matches, [DERSIG](../../BtcLean/Impl/ISA/Spend/KeyHashEncodingError.lean)
tests the body before verification. If WITNESS is set, any
unexpected witness also makes the input fail. A failure with
flags clear cannot become an acceptance. A strict body and no
witness preserve the original result. All [eight signed
examples](../../BtcLean/Impl/ISA/Spend/LegacyHashModeFlags.lean)
therefore pass under every flag setting. This rule states the
target for the machine proofs. Those proofs still need to follow
the flag word through each linked caller. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashModeFlags`.

[The ordinary examples](../../BtcLean/Impl/ISA/Spend/LegacyHashAll.lean)
spend the third input with method one. The two unlocking scripts
differ at byte 70. The kernel checks the 172-byte preimage and its
double SHA-256 once. [Both signatures](../../BtcLean/Impl/ISA/Spend/LegacyHashAllFields.lean)
have strict DER encodings and two unpadded 32-byte fields.
[The independent checker](../../BtcLean/Impl/ISA/Spend/LegacyHashAllVerdict.lean)
accepts the signed input and rejects the changed scalar. Its Jacobian
calculation uses the proved equality to affine multiplication.
The machine proofs must supply their own writer paths and returns.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict`.

The [rejection example](../../BtcLean/Impl/ISA/Spend/LegacyHashInvalidPair.lean)
keeps the same key and hash type. Both DER integers equal the digest
as a big-endian integer. Both parses succeed, but the signature fails
verification. These two independent Script results give the expected
verdicts for the linked proofs. Replay both with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair`.

The [four SIGHASH_ALL paths](../../BtcLean/Impl/ISA/Spend/KeyHashAllPairAgreement.lean)
use one input and one ordered list of spent coins. The theorem assumes
membership in a weight-bounded block, clear flags, two complete pushes,
a matching parsed public key and two 32-byte signature fields with
nonzero first bytes and values below the group order. Each linked
signer computes the digest. The check uses the measured crypto and
runtime contracts. The independent Script verdict fixes the result.

The [return witnesses](../../BtcLean/Impl/ISA/Spend/KeyHashAllFour.lean)
read both Go error interfaces and both Core Boolean registers. Both
Go stacks return to depth zero. Core restores the saved registers
and writes status zero on success or two on failure. The
[examples](../../BtcLean/Impl/ISA/Spend/LegacyHashAllFour.lean) use
the same 172-byte signing message. Increasing the second scalar by
one changes the accepted spend to a parsed rejection. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashAllFour`.

[The strict SIGHASH_ALL result](../../BtcLean/Impl/ISA/Spend/KeyHashShortAllAgreement.lean)
and [its missing-output SINGLE counterpart](../../BtcLean/Impl/ISA/Spend/KeyHashShortSingleAgreement.lean)
admit all scalar widths that pass the independent parser on strict
DER. The caller supplies no split points or scalar bounds. Both
proofs use clear flags, one input in a weight-bounded block, ordered
coins, two complete pushes and a matching parsed key. The measured
runtime and crypto contracts include the RV64 snapshot copy service.

[PublicVerdicts](../../BtcLean/Impl/ISA/Spend/KeyHashPublicVerdicts.lean)
keeps all four returned states together. It relates the two Go nil
tests and retained true bytes, both Core result registers, both Core
status words and all four caller returns. The ordinary proof supplies
a matching x86-64 Core witness for each choice of private scratch.
[The examples](../../BtcLean/Impl/ISA/Spend/LegacyHashShortFour.lean)
use the same coin, 172-byte preimage and object representation. The
sign-padded high-S signature passes. A signature with two one-byte
values equal to one parses and fails verification. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashShortFour`.

[The matched btcd theorem](../../BtcLean/Impl/ISA/Spend/KeyHashMatchedGo.lean)
derives the method from the final byte of the first unlocking
push. It needs clear flags, a selected input of a transaction in
a weight-bounded block, ordered spent coins, two complete nonempty
pushes and the matching twenty-byte commitment. It does not require
a successful parse of the signature or key. Both machines check
their parsers before selecting the constant digest for missing-output
SINGLE or computing the ordinary digest for the other method bytes.

[The two actual returns](../../BtcLean/Impl/ISA/Spend/KeyHashGoResult.lean)
use the same measured parser choices. The witnesses read the error
interface, caller stack and final depth. Both nil tests agree with
the selected Script result, including rejection before a digest
request. Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashMatchedGo`.

[The four method-one results](../../BtcLean/Impl/ISA/Spend/KeyHashEncodedAllAgreement.lean)
and [the four missing-output SINGLE results](../../BtcLean/Impl/ISA/Spend/KeyHashEncodedSingleAgreement.lean)
now take strict DER alone for the signature body. They still require
a matching parsed key, two nonempty pushes, clear flags, ordered
spent coins, a selected input in a weight-bounded block and the
explicit runtime and crypto contracts. Each measured prefix,
payload and scalar comes from the original bytes.

Both btcd callers can reject before requesting a digest. The
two Core callers process the same strict fields through
normalization and verification. [Six fixtures](../../BtcLean/Impl/ISA/Spend/LegacyHashEncodedFour.lean)
share a signing digest and distinguish the parser test from the
public verdict. The high-S signature passes and two one-byte ones
fail after parsing. Both zeros, a value equal to the group order,
and excessive width in either position give four parser rejections
in btcd and the same four public rejections in Core. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashEncodedFour`.

[The native P2PKH comparison](p2pkh/run.sh) rebuilds the pinned
clients for the host from two local Git repositories. It needs the
Core v28.0 build prerequisites, Go 1.26.11 and a new output directory.
It leaves both source checkouts untouched and saves the archives'
contents, build logs, executables and three TSV files in the output
directory. From the btclean root, run

```sh
bash Verification/ISA/p2pkh/run.sh /path/to/btcd /path/to/bitcoin /tmp/p2pkh-results
```

[Lean](p2pkh/P2PKH.lean) writes 25 transactions and coin lists
under the 96 valid flag combinations. Each client reads the same
bytes, checks its own flag constants and verifies input 2 against
the independent verdict. The [frozen hashes](p2pkh/SHA256SUMS)
cover every row, including each btcd error stage and Core status.
Both clients accept 1,248 rows and reject 1,152. On 16 rows with
a long signature and an unexpected witness, btcd rejects the
witness in the constructor and Core reports a DER error. Agreement
concerns the Boolean result. These finite host runs complement the
linked proofs for the pinned Linux targets.

[Both btcd constructors](../../BtcLean/Impl/ISA/Spend/UnexpectedWitnessAgreement.lean)
reject an unexpected witness before Execute. The selected
transaction belongs to a block within the weight limit. Its
unlocking script and the selected locking script parse completely
and each fits in 10,000 bytes. The locking script is nonempty,
matches neither P2SH nor a witness program, and the selected
witness contains at least one item.

The original [btcd flag argument](../../BtcLean/Impl/ISA/Spend/WitnessFlags.lean)
has P2SH and WITNESS set, with the other five consensus switches
free and policy off. Both [initial memories](../../BtcLean/Impl/ISA/Spend/WitnessCaller.lean)
include the selected slot, both scripts and the actual witness
count. These paths read only the count from the witness header.
The construction leaves witness backing bytes unconstrained.
The existing allocation and error-conversion responder supplies
the four objects and the copied interface value. Each measured
return restores the caller, exposes a nil engine and reports
error 63 regardless of the Execute continuation.

[The P2PKH corollary](../../BtcLean/Impl/ISA/Spend/KeyHashUnexpected.lean)
allows any complete bounded unlocking script. Its two signed
examples have a witness containing one empty item. Both return
the same error under all 32 admitted flag words, including the
long signature with DERSIG set. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashUnexpected`.

[FlaggedConstructors.branches_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashMatch.lean)
covers both btcd binaries across all 96 admissible consensus flag
words. The transaction belongs to a block within the weight limit.
The coin list has one entry per input. At the selected index the
spent output commits to a 20-byte key hash and the unlocking script
contains exactly two complete pushes of 1 to 520 bytes each.

* With WITNESS set, any nonempty witness stack at this input gives
  NewEngine error 63, even if its only item is empty.
* Otherwise both constructors succeed. If HASH160 of the second
  push differs from the commitment,
  [both Execute calls](../../BtcLean/Impl/ISA/Spend/KeyHashMismatchAgreement.lean)
  return error 21 at EQUALVERIFY. The verdict agrees with `scriptCheck`
  for every choice of scratch memory in the digest and error replies.
* A match reaches CHECKSIG and [both linked calls to
  parseBaseSigAndPubkey](../../BtcLean/Impl/ISA/Spend/KeyHashParser.lean).
  Each parser sees the original key and signature bytes, flag word,
  selected input index and stripped transaction body.

Both engines reset the code separator when they enter the locking
script. The [RV64 proof](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagSeparator.lean)
and [x86-64 proof](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagSeparator.lean)
track the eight-byte field at engine offset 168 through the digest
calls, the commitment push and EQUALVERIFY. At CHECKSIG dispatch
the offset is still zero, so the entire P2PKH locking script is
available for legacy signing.

[ParserReached.encoding](../../BtcLean/Impl/ISA/Spend/KeyHashEncodingRequest.lean)
continues from these parser states to `checkSignatureEncoding`.
Both calls save the same hash-type byte and pass the same remaining
prefix. [Script](../../BtcLean/Impl/ISA/Spend/SignatureGate.lean)
exempts an empty signature, which these pushes exclude. A one-byte
signature leaves an empty prefix and fails the encoding rule exactly
when DERSIG is set.

[The flag tests](../../BtcLean/Impl/ISA/Spend/SignatureFlags.lean)
read bit 6 for DERSIG. The other signature and key policy masks
are clear. From the first mask test with that bit set, the
[RV64](../../BtcLean/Impl/ISA/RV64/ExecuteSignatureLength.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/ExecuteSignatureLength.lean)
blocks branch on prefix lengths below 8, from 8 through 72, or
above 72. [EncodingReached.length](../../BtcLean/Impl/ISA/Spend/KeyHashEncodingLength.lean)
connects these branches to the parser's exact prefix and retained
transaction. The two out-of-range cases fail Script's DER rule.
For a single hash-type byte, `LengthReached.one_byte` checks the
zero lengths and the two short-body branch destinations. These
destinations precede the error returns. The middle branch still
needs the DER content checks.

With DERSIG off, [both encoding checks](../../BtcLean/Impl/ISA/Spend/KeyHashKeyParser.lean)
return nil on each target. Each call to `ECDSAPubKeyParses`
receives every byte of the pushed key with read access. Both
engines retain the signature, saved method and transaction records.
[FlaggedConstructors.encoding_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashEncodingDecision.lean)
ties both branches and both public rejections to the selected
spend without a signature-validity premise.

[KeyParserReached.answers](../../BtcLean/Impl/ISA/Spend/KeyHashParseAnswers.lean)
continues the DERSIG-off path. Both targets test the key reply in
linked code. Only a successful key parse requests the signature
prefix before the saved hash type. The existing crypto contracts
model SEC1 key parsing, lax DER parsing and scalar range checks.
The flags and transaction records survive independent scratch
writes at each call. `EncodingDecision.failedParse` proves that
either parse failure forces `scriptCheck` to reject.

[FlaggedConstructors.parser_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashParserDecision.lean)
includes the two early public errors and the DERSIG length branches.
With a matching key hash and DERSIG off it also follows the linked
return instructions from `parseBaseSigAndPubkey` back into
`parseBaseSigVerifier`. [The two results](../../BtcLean/Impl/ISA/Spend/KeyHashParserResult.lean)
agree on the method word and on whether the error interface is nil.
A zero method byte can accompany success. Each failure returns the
linked error interface and implies independent Script rejection.

[ResultsReached.choose](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierChoice.lean)
then follows each error tag into the enclosing verifier. A non-nil
tag selects the error path. A nil tag selects the signature prefix
and [script index one](../../BtcLean/Impl/ISA/Spend/VerifierScript.lean).
The second header has length and capacity 25. The code separator
is still zero. Both branches preserve the flag word and transaction
records.

[ChoicesReached.build](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierRecord.lean)
checks the returns from `parseBaseSigVerifier` and then
`newBaseSigVerifier` to CHECKSIG. The two constructors agree on
whether the error interface is nil. A parse error leaves all 36
words of the 288-byte result zero and carries the linked error back
to the opcode. On success both callers receive a base-verifier
tag and the selected argument fields.

[RecordsReached.route](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierRoute.lean)
follows both copies of each record in CHECKSIG. The flag word and
transaction survive. `EncodingDecision.routeAgreement` ties both
branches to the same nil test and both successful calls to the
linked entry of `sigVerifier.Verify` with their saved return links.
A parse error bypasses that call. For every pair of allocation and
classification replies the bypass supplies a false Boolean, and
the independent ECDSA check fails for every digest.

The [NULLFAIL mask proofs](../../BtcLean/Impl/ISA/Spend/NullFailFlags.lean)
cover all consensus flag words. RV64 masks the engine word with
512. x86-64 tests bit nine after a 32-bit load. Both tests find the bit clear.
Starting with a false result at the measured branch,
[RV64](../../BtcLean/Impl/ISA/RV64/ExecuteSigDecision.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/ExecuteSigDecision.lean)
`sigFalseWith` select zero data and length for the result slice.
The x86-64 entry also requires a nil Taproot context.

[RoutesReached.terminal](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierTerminal.lean)
uses the original engine fields to discharge these conditions after
every parse-error bypass. The [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagTerminal.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagTerminal.lean)
handlers push the nil slice and return to Step. The x86-64 proof
also recovers the clean-stack bit from the original flag argument.
Each Execute call drops the sole false item and returns `ErrEvalFalse`
(10) at depth zero through its saved link.

[FlaggedConstructors.verifier_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierDecision.lean)
starts from the same selected transaction, coins and two complete
pushes. It retains the unexpected-witness and hash-mismatch returns.
On a match with DERSIG off, a failed public key parse or signature
parse gives the same public verdict as `scriptCheck`. This holds for
all permitted scratch choices at each service call. Two successful
parses reach the linked verifier with its receiver.

[TerminalsReached.remove](../../BtcLean/Impl/ISA/Spend/KeyHashVerifierRemoval.lean)
retains the parse-error returns and follows the successful calls
through the linked base verifier on
[RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagRemoval.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagRemoval.lean).
At `removeSignature` the script is the 25-byte locking program.
The signature includes the final hash type byte even though the
parser omitted that byte. Applying `findAndDelete` to this script
and the push encoding of this signature gives `keyHashCode`. Both
calls retain the flags and selected transaction.

Given the reached call on [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagScriptCode.lean)
or [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagScriptCode.lean),
`RemovalReached.scan` follows the linked push construction and the
25-byte scan through both `findAndDelete` and `removeSignature`
returns. The returned bytes equal `keyHashCode` for independently
chosen scratch at the pattern and output allocations. The original
flags, input index and eight copied transaction words survive.
`RemovalScan.continueWith` keeps both choices in scope for the next
caller.

[FlaggedConstructors.signing_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashSigningDecision.lean)
extends the same selected spend across both removal returns. Every
successful parse with DERSIG off reaches the two linked calls to
`calcSignatureHash`. The [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagHashCall.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagHashCall.lean)
callees see the selected transaction body, input index, final
signature byte and returned script code. Both engines retain the
original flags. [SigningReached.advance](../../BtcLean/Impl/ISA/Spend/KeyHashSigningCall.lean)
and `SigningThrough.advance` carry the same parser replies and
allocator choices into proofs about these callees.

[FlaggedConstructors.signing_modes_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashSigningModes.lean)
checks the low five bits of the method. Only SIGHASH_SINGLE
(value three) reads the selected transaction's output count.
If the selected input has no matching output in that mode, both
[RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagSingle.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagSingle.lean)
return the exceptional digest through the saved verifier link.
For every allocator scratch choice the 32 bytes are `0x01` followed
by 31 zeros, as required by `Sighash.legacy_single_bug`. All other
cases reach the script filter. Both branches preserve the flags,
input index and transaction.

The [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagCache.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagCache.lean)
proofs recover the nil signature cache at engine offset 88 from
the original constructor. Given the matching parser path and
exceptional digest return, `RemovalReached.dispatch` follows the
linked selectors to the [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagSigningDispatch.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagSigningDispatch.lean)
`ECDSAVerify` entries. Both calls retain the original flag word,
input index and transaction.

For a missing-output SINGLE call, `RemovalReached.request` reads
the pushed key, the signature without its final hash-type byte and
the 32-byte digest from the [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagSigningRequest.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagSigningRequest.lean)
argument slices. Each call meets the existing ECDSA contract.
Applying `ScriptCrypto.verify` to the measured arguments yields
`keyHashSignature` for the selected input.

The return proofs accept a scoped ECDSA reply and the caller's
flag word. On [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessProofReturn.lean),
`ProofGrant.returnsWith` checks four returns to CHECKSIG at +2048.
Given the digest path and agreement with the measured Boolean,
[ProofReturned.handlerFor](../../BtcLean/Impl/ISA/RV64/EngineWitnessProofHandler.lean)
recovers the original flags and saved words.
On [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessDispatchHandler.lean),
`CryptoReturned.handlerWith` takes the checked return to +2331,
parser state and policy reads and recovers the original handler
frame. The earlier clear-flag theorems specialize these proofs
to zero.

[FlaggedConstructors.signing_execute_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashSigningExecute.lean)
connects both flagged calls to the checked public returns. The
constructor, handler and removal states belong to the same selected
two-push spend. The x86-64 path also carries the allocator reply
and search trace that preserve the thread base.

For a matching hash with DERSIG clear, a parse error returns false.
With two successful parses and no output at the SINGLE index, each
machine reads the actual verifier arguments. A true result allocates
and stores one byte. A false result selects a nil slice and returns
error 10. Both [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagSigningExecute.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagSigningExecute.lean)
retire the public return with an empty stack. The caller observes
`scriptCheck` for every permitted choice of scratch memory.
These proofs use the existing runtime and ECDSA contracts.

[Both btcd binaries](../../BtcLean/Impl/ISA/Spend/KeyHashAdmittedSigning.lean)
also cover a matching key and a strict signature body with DERSIG set.
An unexpected witness still returns error 63 from `NewEngine`.
Otherwise [the two key parser calls](../../BtcLean/Impl/ISA/Spend/KeyHashAdmittedKey.lean)
agree on the key bytes, saved signature and hash type. Both retain
the selected transaction and flags. An error from
[either parser](../../BtcLean/Impl/ISA/Spend/KeyHashAdmittedTerminal.lean)
returns false. A successful parse with SINGLE and no matching output
[returns the selected verdict](../../BtcLean/Impl/ISA/Spend/KeyHashAdmittedExecute.lean)
for every permitted service reply. Other successful parses reach
the script filter.

[The remaining signing modes](../../BtcLean/Impl/ISA/Spend/KeyHashAdmittedReturned.lean)
continue from that filter on [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagOrdinary.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagOrdinary.lean).
Each machine reads the selected input and transaction from the
original caller's memory. It copies the transaction, applies the
selected signing mode, serializes the result and appends the hash
type. The [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagDigestAnswer.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessFlagDigestAnswer.lean)
verifiers read the key, signature and resulting digest at the
measured call. Under the existing service contracts, both public
returns agree with `scriptCheck` for every permitted scratch choice.
`admitted_execute_of_weight` requires a matching key and, when
DERSIG is set, a strict signature body. It places no further
restriction on the hash type, key shape or parser result.

[Core on RV64](../../BtcLean/Impl/ISA/RV64/VerifyZeroOutcome.lean)
reads the original empty push and the complete key. The return to
`0x6200` restores the saved registers, clears `x10` and leaves status
2 for a matching hash or 11 for a mismatch at `0x4000`.

[Core on x86-64](../../BtcLean/Impl/ISA/X86/VerifyZeroPublic.lean)
retains a concrete return and covers all permitted hash and comparison
replies. The restored caller at `0x5000` sees zero in `RAX` and reads
the same status through its original error pointer.

[Candidate.agree_four_of_weight](../../BtcLean/Impl/ISA/Spend/CandidateFour.lean)
covers every locking script up to 10,000 bytes, including a matching
P2SH lock with the flag enabled. The unlocking script also fits in
10,000 bytes. It contains zero to 1,000 complete data pushes of one
to 520 bytes each, followed by a token the reader can't finish.

For a selected input in a block within the weight limit, the four
returned decisions equal `scriptCheck` for every consensus flag word.
Core returns zero and writes status 15 on both targets. Both btcd
constructors return nil engines and report error 48 for active P2SH
or 27 otherwise. `FourObserved.readbacks` reads those results from
the same four states that supply the verdicts.

[All four callers](../../BtcLean/Impl/ISA/Spend/FullSuffixFour.lean)
reject the same input when the next token is truncated after one to
1,000 pushes of one to 520 bytes each. The btcd constructors detect
the failed read before execution. Core executes the prefix and frees
its stack before returning. Both scripts fit in 10,000 bytes, and the
locking length differs from 23. This covers every P2PKH output under
the unlocking conditions, for all flags and witnesses.

[Core on x86-64](../../BtcLean/Impl/ISA/X86/VerifySuffixPublic.lean)
reaches the failed read after one to 1,000 positive pushes. Each
payload occupies at most 520 bytes. The [failed read](../../BtcLean/Impl/ISA/X86/EvalSuffixRead.lean)
retains the complete stack. The [verifier](../../BtcLean/Impl/ISA/X86/VerifySuffixRoute.lean)
releases each payload and the full slot array. It returns zero at
the original caller address with error 15 in the status slot.

[Core on RV64](../../BtcLean/Impl/ISA/RV64/VerifyFullSuffix.lean)
can reach the failed read after one to 1,000 successful pushes of
1–520 bytes each. The [interpreter](../../BtcLean/Impl/ISA/RV64/EvalSuffix.lean)
installs the payloads in order. The failed read reports error 15.
The [verifier](../../BtcLean/Impl/ISA/RV64/VerifySuffixCleanup.lean)
skips the locking script, releases the occupied stack and returns
zero at the caller's original address. Each script may use up to
10,000 bytes.

[A failed next read](../../BtcLean/Impl/ISA/Spend/FailedSuffix.lean)
leaves the preceding tokens intact. Their encoded lengths no longer
cover all the bytes, so both `Parses` and `isPushOnly` fail.
For a malformed script, an empty token list means the first read
failed. A nonempty list records the complete prefix.

[All four callers](../../BtcLean/Impl/ISA/Spend/FullTruncatedFour.lean)
reject the selected input when the first scriptSig read fails and
each script occupies at most 10,000 bytes. This result excludes
23-byte locking scripts, which take a separate btcd constructor
branch. It covers every P2PKH locking script. The four return
values and the two Core status checks all agree with `scriptCheck`.
The btcd error objects hold 27. The Core status slots hold 15.

[The Core loader](../../BtcLean/Impl/ISA/Core/FullUnlockEntry.lean)
keeps the scriptSig header at `0x2000` and places the script bytes
in a [separate buffer](../../BtcLean/Impl/ISA/Core/FullUnlock.lean)
from `0x14000` through `0x1670f`. Each script can occupy up to
10,000 bytes. A failed first read reaches the original caller on
[RV64](../../BtcLean/Impl/ISA/RV64/VerifyFullTruncated.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/VerifyFullTruncated.lean).
Both verifiers return zero and store error 15.

[All four callers](../../BtcLean/Impl/ISA/Spend/KeyHashTruncatedFour.lean)
reject a P2PKH spend when the first token is truncated and scriptSig
fits in the two Core input buffers. All four report the selected
input's false `scriptCheck` verdict. The [btcd constructors](../../BtcLean/Impl/ISA/Spend/MalformedConstructors.lean)
return nil engines and error 27. Both Core verifiers return zero
with error 15. This proof covers every consensus flag word and
independent starting memories for the two btcd callers.

The btcd constructors on
[RV64](../../BtcLean/Impl/ISA/RV64/EngineMalformedPath.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineMalformedPath.lean)
reject any malformed scriptSig within the 10,000-byte script limit.
The locking script must also fit and its length must differ from 23.
Both proofs start with arbitrary underlying memory and install the
selected input and actual witness count. Each proof identifies the
failed read, the error string and the caller's return. The engine
is nil and the non-nil error points to code 27.

For any malformed scriptSig,
[the two btcd constructors](../../BtcLean/Impl/ISA/Spend/CandidateConstructors.lean)
return a nil engine and a non-nil error. Each script can occupy
10,000 bytes. The caller gets error 48 when P2SH is enabled and the
locking script matches `OP_HASH160 <20 bytes> OP_EQUAL`. The scanner
runs before the parser in that case. Even if the tokenizer builds
an error during the scan, the constructor returns its own push-only
error. Every other lock and flag combination returns error 27.

On [RV64](../../BtcLean/Impl/ISA/RV64/EngineCandidatePath.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineCandidatePath.lean),
`Path.readback` reads the first eight bytes through the returned error
interface. The [same installed memory](../../BtcLean/Impl/ISA/Spend/CandidateMemory.lean)
supplies both branches on each target, including the selected
witness count and the code for the push-only scan.

A 23-byte scriptPubKey can take the same parser path. On
[RV64](../../BtcLean/Impl/ISA/RV64/EngineCandidateOutside.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineCandidateOutside.lean),
`rejectOutside_of_weight` covers any malformed scriptSig when P2SH
is off or the lock misses the template. The constructor tests the
low flag bit and, if set, checks the lock at `0x9000`. Both paths
return to `0x5000` with a nil engine and error 27.

An enabled, matching P2SH lock takes the push-only check first.
The [RV64](../../BtcLean/Impl/ISA/RV64/EngineCandidateMemory.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineCandidateMemory.lean)
caller images include that scanner. The
[RV64](../../BtcLean/Impl/ISA/RV64/EngineCandidateImage.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineCandidateImage.lean)
`pushErrorImage` proofs supply the tokenizer's error helpers at the
scanner's stack depth. The parser's error 27 theorem excludes this path.

[Core on x86-64](../../BtcLean/Impl/ISA/X86/VerifyTruncatedPublic.lean)
also returns error 15 on a truncated first token. The caller has room
for 3,840 bytes. The [interpreter](../../BtcLean/Impl/ISA/X86/EvalTruncated.lean)
handles a readable script up to 10,000 bytes. The verifier returns
to `0x5000` with `RAX` clear and the original TLS base.

[Core on RV64](../../BtcLean/Impl/ISA/RV64/VerifyTruncatedOutcome.lean)
returns error 15 if the first scriptSig token runs out of bytes.
The caller supplies up to 3,840 scriptSig bytes. The proof loads the
selected input, coin and witness, follows the two fills and the
failing read, then returns to `0x6200` with `x10` clear.

An [empty public key](../../BtcLean/Impl/ISA/Spend/ZeroKeyPair.lean)
above a signature of zero to 520 bytes always fails P2PKH in the
[Script specification](../../BtcLean/Impl/ISA/Spend/KeyHashZeroKey.lean).
A hash mismatch fails EQUALVERIFY first. If the hash matches and
DERSIG rejects a nonempty signature, the error is `sigDer`.
Otherwise the empty key leaves a false result at CHECKSIG. The
four-way theorem below requires a nonempty public key.

For the same empty-key input, [RV64 Core](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyUnlock.lean)
returns from the unlocking interpreter with two occupied headers and
the empty key on top. A nonempty signature retains its payload.
[The locking call](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyLock.lean)
uses the original consensus flags and selected witness for any locking
script up to 10,000 bytes. The P2SH bit selects the saved stack copy.
When OP_DUP comes first, [the checked trace](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyContext.lean)
reaches its entry and preserves the unread suffix. This uses the
verifier's supplied caller memory and runtime responses. The trace
ends before OP_DUP executes.

Given a P2PKH lock with a 20-byte commitment,
[OP_DUP](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyDup.lean)
retains the signature and appends a second empty key. The three items
occupy a four-slot array. [The next dispatch](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyEnter.lean)
reaches the linked HASH160 handler at EvalScript +1630. The checked
state retains both charged opcodes, the unread commitment and the
saved stack selected by the original P2SH bit.

[The RV64 HASH160 path](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyHashThrough.lean)
starts in that same handler state. The two calls on each hash object
use the existing Write and Finalize contracts. Each contract permits
independent scratch bytes. The final response at EvalScript +13070
holds HASH160 of the empty vector and preserves the saved stack,
flags and original checker pointer. Comparing this digest with the
commitment is a later step.

The empty key requires no payload allocation in DUP. The original
[RV64 allocation service](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyService.lean)
would leave the index at two when storing the digest. An additional
fixture handles the 20-byte request at index two with return address
EvalScript +1912. It uses the existing allocator ABI and reservation
proof to return payload two and advance to three. The combined
[service](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyPool.lean)
preserves every other response. The
[prefix replay](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyReplayLock.lean)
checks that the same runtime still answers all earlier calls through
the unlocking return, optional backup, locking entry and DUP.

After the duplicate is removed,
[the 20-byte allocation](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyAllocate.lean)
uses the new response at EvalScript +1912. The
[copy and release](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyStacked.lean)
place the digest in slot two and release the temporary buffer. The
interpreter reaches the depth check with the signature, empty key
and digest intact.

The [commitment comparison](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyDecisionThrough.lean)
uses the loaded twenty bytes and the published digest. The path
includes an admissible comparison reply and covers every such
reply. On a mismatch the
[locking interpreter](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyMismatch.lean)
sets error 11, releases its reader and returns zero to VerifyScript
at +328. The caller must still release the two stacks.

For an empty key whose HASH160 differs from the commitment,
[RV64 Core](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyRejectWeight.lean)
agrees with `scriptCheck` under the block weight and selected
input and coin hypotheses. The installed caller supplies the actual
transaction and witness. Both P2SH settings and both empty and
nonempty signatures reach the cleanup path. The
[returned state](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyRejectWitness.lean)
has PC `0x6200`, zero in `x10` and error 11 after stack cleanup.
This theorem covers unequal commitments. A matching commitment
continues to CHECKSIG.

[The four public callers](../../BtcLean/Impl/ISA/Spend/KeyHashPushedFour.lean)
agree on P2PKH inputs whose scriptSig contains exactly two complete
data pushes. The signature may be empty. The key must be nonempty
and each payload must fit in 520 bytes. The selected transaction,
spent coin, block weight and flags satisfy the same bounds as in
the nonempty case.

[The independent reader](../../BtcLean/Impl/ISA/Spend/KeyHashPushPair.lean)
can return two tokens before a truncated suffix. `Parses` checks that
their encoded widths cover every byte. The first opcode must be at
most 78, since OP_1 also has an empty payload but pushes the number 1.
The theorem retains all four return PCs, both btcd error interfaces,
both Core result registers and both Core status words.

[The btcd callers](../../BtcLean/Impl/ISA/Spend/KeyHashZeroObserved.lean)
retain the first opcode. OP_0 supplies a nil slice. PUSHDATA1,
PUSHDATA2 and PUSHDATA4 supply a zero-length slice backed by the
original script. The key checker uses the actual offset in that
script. A matching hash produces error 10, a mismatch produces 21
and an unexpected witness produces 63 before Execute runs.

The btcd OP_0 handlers can push a nil slice above an existing stack
prefix when capacity remains and the write barrier is disabled.
[RV64](../../BtcLean/Impl/ISA/RV64/ExecuteNilReturn.lean) starts at
the dispatcher and returns to its saved link.
[x86-64](../../BtcLean/Impl/ISA/X86/ExecuteNilReturn.lean) starts at
the selected handler and returns through both links to Step.
These results require the nil argument. An explicit zero length in
a PUSHDATA header uses the original script buffer instead.

For an [empty key](../../BtcLean/Impl/ISA/Spend/ZeroKeyDispatch.lean),
the second read consumes the remainder of scriptSig. A positive
data opcode keeps the script buffer even for an empty payload.
On [RV64](../../BtcLean/Impl/ISA/RV64/ExecuteZeroKeySwitch.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/ExecuteZeroKeySwitch.lean),
`executeZeroKeySwitchHolding` starts from a successful NewEngine
return with CLEANSTACK off. Under the parser, frame and runtime premises,
both stack entries survive DropN and the switch. Execute is ready
to read the nonempty locking script at offset zero.

With the empty key on top, btcd executes the locking script's OP_DUP.
The [RV64](../../BtcLean/Impl/ISA/RV64/ExecuteZeroKeyDup.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/ExecuteZeroKeyDup.lean)
paths preserve the two original slots. The duplicate retains the
same opcode and signature offset, including when the key uses a
multi-byte length header. Step resumes with three entries and one
charged operation.

The [x86-64 service](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyShaService.lean)
responds to the measured empty SHA-256 request. The positive-length
service declines this request. Both use the same memory effect. The
[checked continuation](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyHashBack.lean)
uses the existing RIPEMD-160 Write and Sum replies. The handler
returns to Step +331 with HASH160 of the empty key on top, two
charged operations and no pending error.

The [RV64 request](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyShaReply.lean)
checks the SHA-256 entry, return link, stack pointer and zero length.
The positive-length reply declines that request. The empty reply uses
the same SHA-256 memory effect. For arbitrary scratch bytes in all
three replies, the [RV64 handler](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyHashBack.lean)
publishes the digest, returns through the dispatcher and resumes
Step at +214 with the original signature and key still present.

The [x86-64 comparison](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyEqual.lean)
uses the commitment from the installed locking script and the digest
that HASH160 just published. The
[unequal branch](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyBranches.lean)
returns to `0x5000` with btcd error 21 and the EQUALVERIFY message.
The equal branch reaches CHECKSIG through the measured dispatcher
with both items intact and the code separator reset.

After equality, the
[x86-64 empty-signature path](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyTerminal.lean)
returns to `0x5000` with `ErrEvalFalse` when both items are empty.
For a nonempty signature the
[legacy verifier call](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyVerifier.lean)
retains the signature bytes, its length and capacity, the key pointer
and zero key length. Both paths start at the same CHECKSIG entry.

With the verifier image installed and the signature nonempty, the
[x86-64 parser](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParser.lean)
retains the original three return addresses. Its
[encoding call](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyEncoding.lean)
spills the empty key pointer, length and capacity. When DERSIG is set,
the [length test](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyLength.lean)
distinguishes prefixes below 8 bytes, above 72 bytes and in between.
All three sizes exclude the final method byte.

The [x86-64 encoding returns](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParseCall.lean)
preserve the method byte and caller frame. With DERSIG clear or
a [passing DER check](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParseDer.lean),
the parser reaches the public-key primitive with the original empty
slice and the return word for +331. The existing positive-key reply
declines this zero-length input for every scratch choice.

The additive [empty-key response](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParseReply.lean)
uses the existing parser memory effect. Its three checks are the
public-key primitive's PC, the +331 link and the zero key length.
The Script length check rejects the empty argument. For every scratch
choice, the [x86-64 caller](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParseExit.lean)
observes zero in AL, preserves its return word and branches to +398
without a signature parser call. This is the internal key error path.

On RV64 the [empty-key caller](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyCompare.lean)
uses the same constructor, script bytes and three scratch choices
from DUP through HASH160 and EQUALVERIFY.
[The locking push](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyNext.lean)
leaves the two original slots and the computed digest beneath the
twenty-byte commitment. The measured bit selects the next branch.

The ordinary [parser frame](../../BtcLean/Impl/ISA/X86/EngineWitnessParserReturnFrame.lean)
and [encoding frame](../../BtcLean/Impl/ISA/X86/EngineWitnessEncodingReturnFrame.lean)
also follow from the
[empty-key requests](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyFrame.lean).
These projections retain the measured links, receiver and signature
slice needed by the x86-64 caller after a failed key parse.

For a nonempty signature reaching the key parser, a rejected empty
key follows the
[record construction](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParserResult.lean)
and the [handler](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParserRoute.lean)
back to the [Execute caller](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyParserReturn.lean).
For every parser, allocation and assignment scratch choice, the
observed x86-64 error is 10 and the final stack depth is zero.

The RV64 [legacy selector](../../BtcLean/Impl/ISA/RV64/EngineWitnessCheckSigLegacy.lean)
still accepts the original two nonempty pushes. Its length bound also
covers the signature in a pair ending in an empty key. The
[parser](../../BtcLean/Impl/ISA/RV64/EngineWitnessSignatureParserFrame.lean)
and [encoding frames](../../BtcLean/Impl/ISA/RV64/EngineWitnessSignatureEncodingFrame.lean)
retain the measured caller. The
[key request](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyParseCall.lean)
selects a [zero-length reply](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyParseReply.lean).
Its guard excludes the earlier positive-length service. RV64 resumes
at offset 252 and takes the checked branch to offset 320.

The [signature error path](../../BtcLean/Impl/ISA/X86/EngineWitnessDerParser.lean)
passes the saved parser and encoding fields to the common x86-64
[record constructor](../../BtcLean/Impl/ISA/X86/EngineWitnessDerConstructor.lean).
The original `ReachedCheckSig.der_execute` call retains its signature
and the same checked parser, copy and handler path.

The RV64 [parser result](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagParserResult.lean)
and [handler return](../../BtcLean/Impl/ISA/RV64/EngineWitnessFlagTerminal.lean)
use the signature frame for both parser callers. A matching hash
with a nonempty signature that reaches the empty-key parser returns
to `0x5000` with a nonnil error interface and zero stack depth.

With DERSIG set, a nonempty malformed signature takes the
[encoding branch](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyDerReturn.lean).
The measured x86-64 return carries that signature error even when the
public key is empty.

The [selected input](../../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyConstructors.lean)
fixes both scripts, the spent output and the witness count in each
btcd constructor. With witness checking enabled, the two count slots
at `0x4048` agree with that input's witness. Unexpected witness data
returns error 63 before either Execute call.

The RV64 [encoding check](../../BtcLean/Impl/ISA/RV64/EngineWitnessDerParser.lean)
uses the same saved frame as the ordinary two-push caller.
[Successful encoding](../../BtcLean/Impl/ISA/RV64/EngineWitnessDerPass.lean)
continues to the key request. On failure the classified error
propagates to the Execute caller before key parsing.

On x86-64, a [failed comparison](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyExecuted.lean)
returns error 21 before CHECKSIG. On equality the
[signature check](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyChecked.lean)
returns error 10 for an empty signature or an empty-key parse failure.
A strict signature fault takes priority over key parsing. The
[return fields](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroKeyObserved.lean)
include the interface, error code, message address and length.

The RV64 [engine](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyExecuted.lean)
takes the observed hash comparison. Equality reaches
[CHECKSIG](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyChecked.lean),
where the original signature bytes and DERSIG bit select the first
fault. The [returned error](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyObserved.lean)
has the linked type table, box fields and nil comparison at `0x5000`.

The [joint call](../../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyAgreement.lean)
uses the same ordered spent outputs, selected witness and Script flags
for the RV64 and x86-64 constructors. With witness checking active,
unexpected witness data returns error 63 first. Otherwise a mismatched
commitment returns 21. A matching commitment returns a classified
signature fault or 10. The
[readbacks](../../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyErrors.lean)
compare each binary's actual returned error fields.

The [two-read proof](../../BtcLean/Impl/ISA/Spend/KeyHashBoundedReads.lean)
covers OP_0 and all three PUSHDATA encodings of empty data.
The 25 pairs in [the fixtures](../../Tests/P2pkhBoundedReads.lean)
check all 16 empty pairs, either single empty push and a nonempty
pair. They also check payload boundaries and reject extra tokens,
malformed tails and small-integer opcodes.

For a transaction in a weight-bounded block, ordered spent outputs
and a selected P2PKH input, the
[bounded agreement](../../BtcLean/Impl/ISA/Spend/KeyHashGoBounded.lean)
requires two complete data reads with opcodes at most 78 and at most
520 bytes per payload. It includes both pushes empty. The active
witness flag requires P2SH. The conclusion retains each case's
execution and service conditions, both returns at `0x5000` and their
register comparisons against the selected Script verdict.

The [Core RV64 trace](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyTrace.lean)
uses the selected transaction and witness from the original loader.
It joins the unlock, lock, digest, publication, commitment comparison
and [rejection](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyTraceReject.lean)
under the same guarded responses. The mismatch path reaches `0x6200`
with a zero return bit and error 11 at `0x4000`.

A matching empty-key commitment takes the
[successful comparison](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyPass.lean).
The [helper entry](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeySigCall.lean)
carries the two original stack vectors and the EvalScript return
link at offset 7352. This path reaches EvalChecksig. The mismatch
return above covers the other comparison result.

When both operands are empty, the
[checker](../../BtcLean/Impl/ISA/RV64/VerifyBothNullReturn.lean)
compares the key bounds without reading a payload byte.
[The helper return](../../BtcLean/Impl/ISA/RV64/VerifyBothNullResult.lean)
clears the success byte at `child sp + 202`. The null key skips
the delete and the reload. The signature pop starts at EvalScript
offset 7402 with the two bounds in registers 13 and 15.
[EvalScript returns](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyResultExit.lean)
one in register 10, a single false item and status zero.
[VerifyScript](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyResultReturned.lean)
then returns zero with error 2 at `0x4000`.
[One trace](../../BtcLean/Impl/ISA/RV64/VerifyBothNullTrace.lean)
runs from the selected matching input through the helper and both returns.

With a nonempty signature the helper still builds the
[signature push](../../BtcLean/Impl/ISA/RV64/VerifyVectorSignaturePush.lean),
deletes it from the script code and tests its encoding.
A push longer than 28 bytes adds one malloc, one header copy and one free.
If DERSIG refuses the encoding, EvalScript
[returns zero](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyDerExit.lean)
with error 23 before the checker runs. Otherwise the
[checker](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeyShape.lean)
refuses the key without copying a byte and VerifyScript ends in error 2.
The [combined trace](../../BtcLean/Impl/ISA/RV64/VerifyZeroKeySignedTrace.lean)
covers both exits for every signature of at most 520 bytes.
Together with the mismatch path, every P2PKH spend with two complete
data pushes and an empty key now has a Core RV64 return.
Core x86-64 is open. See [the handoff](../../docs/next.md).

[The btcd unlocking loop](../../BtcLean/Impl/ISA/Spend/KeyHashPushes.lean)
distinguishes OP_0 from a data push with a zero length field. On each ISA,
DUP preserves the key and the start of its token in scriptSig. Both
targets carry the original key and signature through the hash
comparison.

[The empty signature](../../BtcLean/Impl/ISA/Spend/ZeroSignatureEncoding.lean)
can start with `00`, `4c00`, `4d0000` or `4e00000000`.
The reader keeps the original opcode, so the key push starts one,
two, three or five bytes into scriptSig. For a nonempty key of at
most 520 bytes, [Script rejects](../../BtcLean/Impl/ISA/Spend/KeyHashZeroSignature.lean)
each of those inputs. The hash comparison decides whether execution
reaches CHECKSIG.

[The four-way P2PKH theorem](../../BtcLean/Impl/ISA/Spend/KeyHashInitialFour.lean)
covers a nonempty signature push or OP_0, followed by one nonempty
key push. All four callers use the same flags, transaction, selected
input and spent coin. The transaction belongs to a block within its
weight limit, the coin list follows input order and WITNESS implies
P2SH. `agree_initialKeyHash_four_with` leaves the faithful Core
representation and x86-64 scratch choice explicit. The result retains
both btcd executions, both Core executions and the exact status words.

[With OP_0](../../BtcLean/Impl/ISA/Spend/KeyHashEmptyFour.lean)
all four callers reject. The first error depends on when the client
checks for an unexpected witness. [Both Core callers](../../BtcLean/Impl/ISA/Spend/KeyHashCoreEmptyObserved.lean)
check the hash and, on a match, the empty signature before they would
check that witness. The x86-64 proof retains a reached return as well
as the result for every permitted comparison reply.

| Input | btcd on both ISAs | Core on both ISAs |
| --- | --- | --- |
| Matching hash | Execute returns error 10. | VerifyScript returns error 2. |
| Mismatched hash | Execute returns error 21. | VerifyScript returns error 11. |
| WITNESS enabled and a nonempty witness | Construction returns error 63 first. | The hash still selects 2 or 11. |

[Four public returns](../../BtcLean/Impl/ISA/Spend/KeyHashFlaggedFour.lean)
agree with `scriptCheck flags coins i tx` for the same input.
`agree_keyHash_four_of_weight` requires a transaction in a
weight-bounded block, an ordered coin per input, the selected input
and coin, a signature and a key pushed as two nonempty items, and
a P2PKH output with a 20-byte hash. WITNESS must imply P2SH.
The theorem allows both outcomes of each parser and the signature
check under the existing runtime and crypto contracts.

`agree_keyHash_four_with` keeps the faithful Core representation
and x86-64 scratch choice explicit. Both Core callers receive
[the same status](../../BtcLean/Impl/ISA/Spend/KeyHashCoreObserved.lean).
[The zero test](../../BtcLean/Impl/ISA/Spend/KeyHashCoreStatus.lean)
on each four-byte word agrees with the result register. The two
btcd callers use the nil error test for the branch actually taken.
An unexpected witness can stop btcd at construction. Core checks
that witness only after the locking script succeeds.

[The RV64 public return](../../BtcLean/Impl/ISA/RV64/VerifyNullOutcome.lean)
uses a transaction from a block within its weight limit and the
corresponding spent coin for the selected P2PKH input. For
`OP_0` and one nonempty key push, both branches restore the caller at `0x6200` with `a0 = 0`.
The status at `0x4000` distinguishes false CHECKSIG (2) from a hash
mismatch (11). The branch proofs [for matching](../../BtcLean/Impl/ISA/RV64/VerifyNullCheckWeight.lean)
and [mismatched keys](../../BtcLean/Impl/ISA/RV64/VerifyNullRejectWeight.lean)
also prove that `scriptCheck` rejects the same input.

[The selected RV64 input](../../BtcLean/Impl/ISA/RV64/VerifyNullSelectedDecision.lean)
supplies the transaction body, input index, witness emptiness and
flag word for every permitted comparison reply. When the key
matches, [the same spend](../../BtcLean/Impl/ISA/RV64/VerifyNullSelectedCheckSig.lean)
reaches `EvalScript+2240` with the original checker and saved stack.

[RV64 Bitcoin Core returns to its caller](../../BtcLean/Impl/ISA/RV64/VerifyNullResultReturned.lean)
with zero in `a0` after a false CHECKSIG result. The status word at
`0x4000` is 2. A [mismatched key](../../BtcLean/Impl/ISA/RV64/VerifyNullRejected.lean)
returns zero with status 11. Both return proofs start from their
respective reached states and retain the supplied caller's memory.

[The RV64 CHECKSIG return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashNullDepth.lean)
releases the key, skips the null signature and keeps the header array address
in `x25`. Execution joins at `+7442` and reuses the first slot for
false. The checked depth test reaches `EvalScript+508`.

[The RV64 verifier](../../BtcLean/Impl/ISA/RV64/VerifyNullUnwind.lean)
uses the saved bounds to release the P2SH copy on failure. A hash
mismatch leaves a key payload to free. A false CHECKSIG result
leaves only the empty Boolean. [Both cleanup paths](../../BtcLean/Impl/ISA/RV64/VerifyNullMainReturn.lean)
release the 96-byte header array and preserve the zero verdict.

[The RV64 comparison](../../BtcLean/Impl/ISA/RV64/VerifyNullDecisionThrough.lean)
consumes the commitment and digest above the null signature and key.
An unequal pair reports error 11, releases the reader and returns
to the locking caller. With an equal pair, the [CHECKSIG call](../../BtcLean/Impl/ISA/RV64/VerifyVectorSigCall.lean)
retains the original flags, stack and checker. The locking caller
still has to produce the public verdict.

[The RV64 unlocking interpreter](../../BtcLean/Impl/ISA/RV64/EvalInitialPushed.lean)
returns two headers and a single key payload. [Both P2SH branches](../../BtcLean/Impl/ISA/RV64/VerifyNullLock.lean)
reach the locking call with that same pair. DUP copies the key and
[HASH160](../../BtcLean/Impl/ISA/RV64/VerifyNullHashThrough.lean)
preserves the selector and saved pair through four independent
scratch replies. [The literal push](../../BtcLean/Impl/ISA/RV64/VerifyNullCommitment.lean)
places the script's 20-byte commitment above the digest. This
establishes the stack that enters the comparison.

[The RV64 CHECKSIG helper](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashNullReturned.lean)
starts at the call reached after a matching P2PKH comparison.
For a null signature and a key of 1 to 520 bytes, an unsupported
key format returns false directly. A supported length and tag
take the key copy path. Reading the two null signature pointers
then returns false without allocating a signature buffer or calling
a cryptographic service. The helper stores false and reports opcode
success. The caller still has to consume both stack items.

[The RV64 key reader](../../BtcLean/Impl/ISA/RV64/EvalInitialRead.lean)
starts with a null item on the stack. The [linked growth helper](../../BtcLean/Impl/ISA/RV64/EvalInitialGrow.lean)
appends the key and advances the cursor. Given a successful return
and the retained bytes, [the caller](../../BtcLean/Impl/ISA/RV64/EvalInitialPublished.lean)
can read both headers and the key payload.

[The x86-64 verifier](../../BtcLean/Impl/ISA/X86/VerifyNullFalseReturn.lean)
tests the remaining empty item before the witness check. It reports
`EVAL_FALSE` (2), releases the optional saved stack and frees the
active four-slot array. The empty item owns no payload. The original
caller regains control at `0x5000` with `RAX = 0`.

[The x86-64 locking interpreter](../../BtcLean/Impl/ISA/X86/VerifyNullPostEval.lean)
resumes when the CHECKSIG helper succeeds with a false output byte.
It releases the key, passes the empty signature without a second
payload release and pushes an empty result. `EvalScript` returns
success and status zero to `VerifyScript`. The verifier still has
to test the remaining item.

[Core's x86-64 public return](../../BtcLean/Impl/ISA/X86/VerifyNullPublic.lean)
uses the selected input and spent output from the same transaction
as `scriptCheck`. Given OP_0 and one nonempty key push, every
permitted reply reaches a false verdict. The [execution
witness](../../BtcLean/Impl/ISA/X86/VerifyNullOutcome.lean)
retains the comparison and the original caller. A hash mismatch
fails `EQUALVERIFY` with error 11. A match produces a false stack
item and error 2. In both cases `RAX` is zero, the saved registers
and TLS base are restored, and the error reaches the caller's own
status word.

[The x86-64 search](../../BtcLean/Impl/ISA/X86/VerifyNullFindReturn.lean)
starts with the one-byte pattern left by the OP_0 builder.
[The reader](../../BtcLean/Impl/ISA/X86/VerifyNullFindComplete.lean)
visits offsets 0, 1, 2, 23 and 24. The push at offset 2 consumes the
entire 20-byte key hash, so a zero inside it cannot start an opcode.
The search reaches offset 25, leaves the script intact and returns
zero removals to `EvalChecksig+552`. Its frame proof supplies the
write bound for the two encoding calls.

[The x86-64 helper](../../BtcLean/Impl/ISA/X86/VerifyNullHelperReturn.lean)
resumes at `EvalChecksig+552` given a search return with zero
removals, the bound on its writes and a script length of 25.
[The method returns false](../../BtcLean/Impl/ISA/X86/VerifyNullMethodBack.lean).
[The caller stores zero](../../BtcLean/Impl/ISA/X86/VerifyNullMethodOutput.lean)
in the interpreter's decision byte and returns one to `EvalScript+13704`.
The opcode executed successfully. The empty signature and the key stay
in the same two slots for the interpreter to consume.

[The x86-64 checker call](../../BtcLean/Impl/ISA/X86/VerifyNullMethodCall.lean)
uses the actual method table and both input slots preserved by the
[encoding checks](../../BtcLean/Impl/ISA/X86/VerifyNullEncoded.lean).
A key with the wrong tag or length takes the direct false branch.
Otherwise [the method copies the key](../../BtcLean/Impl/ISA/X86/VerifyNullMethodCopy.lean)
and [reads equal signature bounds](../../BtcLean/Impl/ISA/X86/VerifyNullCheckerEmpty.lean).
[Both paths](../../BtcLean/Impl/ISA/X86/VerifyNullMethodDecision.lean)
skip signature allocation and verification. For every key of 1 to
520 bytes [the method returns](../../BtcLean/Impl/ISA/X86/VerifyNullMethodReturn.lean)
to `EvalChecksig+716` with `RAX = 0`. The enclosing helper's success
byte remains one. The caller still has to store the false result.

Given the `FindAndDelete` return with zero removals and the bound on
its writes, [the x86-64 helper](../../BtcLean/Impl/ISA/X86/VerifyNullEncodingReady.lean)
keeps the empty signature and key in their original slots. The
[signature encoding check](../../BtcLean/Impl/ISA/X86/VerifyNullEncodingEmpty.lean)
reads equal vector bounds and takes the success branch without reading
a payload byte. Its [return](../../BtcLean/Impl/ISA/X86/VerifyNullSignaturePassed.lean)
reaches `EvalChecksig+662` even when `DERSIG` is set. The
[key encoding check](../../BtcLean/Impl/ISA/X86/VerifyNullEncodingKey.lean)
uses the same consensus word and returns one at `EvalChecksig+685`.
Both results concern encoding. The checker still has to determine
the signature result.

[The x86-64 signature builder](../../BtcLean/Impl/ISA/X86/VerifyNullConstructed.lean)
produces the one-byte search pattern `00` for an empty signature on
the matching path. The checked builder writes the header and
[skips the payload loop](../../BtcLean/Impl/ISA/X86/EvalSignatureEmpty.lean).
When it returns to `EvalChecksig`, the stack frame still holds all 25
bytes of the original locking script.

[The x86-64 mismatch return](../../BtcLean/Impl/ISA/X86/VerifyNullReturn.lean)
takes the status 11 exit at `VerifyScript+523` through the public RET.
With P2SH enabled the saved stack owns one key and an empty signature.
[Its destructor](../../BtcLean/Impl/ISA/X86/VerifyNullSavedRelease.lean)
frees the key and array. Both branches release the active key and
four-slot array, check the guard and return `RAX = 0` at `0x5000`.

[The x86-64 EQUALVERIFY branch](../../BtcLean/Impl/ISA/X86/VerifyNullVerifyPath.lean)
publishes the empty Boolean on a mismatch, releases the reader
and returns to `VerifyScript+523` with `RAX = 0` and status 11.
A matching comparison publishes a one-byte true value and
releases it before reading CHECKSIG. [The reached path](../../BtcLean/Impl/ISA/X86/VerifyNullWitness.lean)
retains the original key, null signature, checker and flags at
the helper entry.

[The x86-64 comparison](../../BtcLean/Impl/ISA/X86/VerifyNullComparePath.lean)
reads the commitment from the original locking script. Every
permitted comparison reply and scratch choice yields the same
equality bit. [A concrete path](../../BtcLean/Impl/ISA/X86/VerifyNullPrefix.lean)
releases both operands and reaches `EvalScript+17868`. At that point
`R13B` records the comparison and CHECKSIG is still unread.

[The x86-64 locking interpreter](../../BtcLean/Impl/ISA/X86/VerifyNullHashComplete.lean)
duplicates the key and computes HASH160. For either P2SH setting
and every permitted choice of the four hash scratch memories, the
depth check reaches `EvalScript+723` with the null signature, key
and computed digest in order. The 20-byte commitment, EQUALVERIFY
and CHECKSIG remain unread.

[The x86-64 Core entry](../../BtcLean/Impl/ISA/X86/VerifyNullLock.lean)
follows the first interpreter return to `VerifyScript+324`.
The initial 24-byte array reply reserves the empty slot in the
pool. The key uses payload index one. With P2SH enabled Core
requests 48 bytes for a copy of both headers and copies only
the key payload. Both branches reach `+408`. The checked trace
ends at the locking call with `+523` as its return address.
It preserves the scripts, flags and witness projection. The
second interpreter and the public verdict are outside this claim.

[Core stack storage](../../BtcLean/Impl/ISA/Core/StackItemsBacked.lean)
counts a 24-byte header even when a push has no payload. Filtering out
empty payloads leaves the protected bytes unchanged. The [reader and
array proofs](../../BtcLean/Impl/ISA/Core/StackItemsBacking.lean)
use that equality to preserve the null slot and each live buffer
when the interpreter appends a key.

[The empty signature case](../../BtcLean/Impl/ISA/Spend/EmptySignaturePush.lean)
starts with `OP_0` followed by one complete, nonempty key push.
[Both btcd callers](../../BtcLean/Impl/ISA/Spend/KeyHashEmptyObserved.lean)
reject this P2PKH input. An unexpected witness can still produce
error 63 in the constructor. Otherwise [Execute](../../BtcLean/Impl/ISA/Spend/KeyHashEmptyRejected.lean)
reports error 21 for a hash mismatch. If the hash matches, CHECKSIG
takes the empty-signature branch, stores false and returns error 10
without consulting the signature parser. The error interface at
`0x5000` is the one selected by the actual call.

[The paired btcd theorem](../../BtcLean/Impl/ISA/Spend/KeyHashGoObserved.lean)
covers the selected signature and key without assuming which check
will fail. The input script must consist of two complete pushes of
one to 520 bytes each. The selected coin must pay to a 20-byte key
hash. The block weight bound, transaction membership, one coin per
input, the selected input and coin, and WITNESS implying P2SH
remain explicit hypotheses. Under the existing service contracts,
[the execution proof](../../BtcLean/Impl/ISA/Spend/KeyHashGoAgreement.lean)
retains every permitted scratch choice on the selected branch.

`agree_go_keyHash_of_weight` also supplies two final states at
`0x5000`. For an unexpected witness, the client reports error 63
at construction. The nil error test uses x11 on RV64 and RBX on
x86-64. Otherwise the test uses x10 and RAX after `Execute`.
Both tests agree with `scriptCheck` on the selected input.
The theorem leaves the key shape, signature encoding, parser
outcome, hash type and witness contents unrestricted.

With DERSIG set, the [classifier](../../BtcLean/Impl/ISA/Spend/DerFailure.lean)
uses the full signature, including its trailing hash type. For a
nonempty push, it returns `none` exactly when the prefix is strict
DER. Starting at the length check, the [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessDerBranch.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessDerBranch.lean)
traces reach the selected branch. A successful check returns nil
and passes the original key to the parser.

Each of the fifteen failures supplies its own error code, message
pointer, and message length to `runtime.convT`. The linked instructions
return the boxed error through the parser and verifier constructor.
CHECKSIG copies the verifier record twice and calls `errors.As`
with a fresh target. Both [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessDerClassify.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessDerClassify.lean)
read the two type descriptors and prove they identify the same
script-error type.

Conversion, allocation, and assignment use explicit runtime contracts.
The [assignment](../../BtcLean/Impl/ISA/Spend/DerAssignment.lean)
preserves the original 24 bytes and copies them to the target for
every permitted scratch buffer. The checked [RV64](../../BtcLean/Impl/ISA/RV64/ExecuteDerLeave.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/ExecuteDerLeave.lean)
returns take a positive response back to the dispatcher with the
original error interface. On [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessDerPropagation.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessDerPropagation.lean),
the dispatcher passes that interface through `executeOpcode`, `Step`,
`executeLoop` and `Execute`. The exact error reaches the original
caller at `0x5000`. Its nil test fails, and the boxed code, message
pointer and length still identify the selected failure.

Replay from the repository root.

```sh
lake build BtcLean
lake env lean Verification/ISA/PathAudit.lean
```

[The consensus words](../../BtcLean/Impl/ISA/Spend/ConsensusFlags.lean)
encode the same seven switches in the two clients. The full masks
are `0x1105b` in btcd and `0x20e15` in Core. The remaining bits
are zero. With policy off, Core's flag precondition requires P2SH
when witness verification is enabled. There are 96 combinations.

[Changing only the witness](../../BtcLean/Impl/ISA/Spend/LegacyHashUnexpected.lean)
preserves the clear-flags signing result. One empty item on the
selected input makes its witness stack nonempty. With a strict
ALL signature the input passes exactly when witness enforcement
is off. With the long ALL signature both witness enforcement and
DERSIG must be off. These are independent Script results. Passing
the words through the linked callers is a separate proof.

[Four signatures fill a 520-byte push](../../BtcLean/Impl/ISA/Spend/LegacyHashLaxSource.lean).
Two preserve the signed ALL and missing-output SINGLE scalars.
Their long length fields have 127 bytes after the first byte.
The sequence length value is ignored. Both INTEGER lengths have
126 initial zeros, both payloads include 32 padding bytes, and
four trailing bytes remain after the second INTEGER. A third
example encodes the group order. A fourth has four significant
length digits and fails to parse.

[The Script verdicts](../../BtcLean/Impl/ISA/Spend/LegacyHashLaxVerdicts.lean)
on the first two are exactly the negation of DERSIG. The other
two always fail. [Both btcd calls](../../BtcLean/Impl/ISA/Spend/LegacyHashLaxGo.lean)
reach their corresponding signature and parser exits with clear
flags, under the explicit parse and crypto contracts.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashLaxGo`.

[Eight signed examples](../../BtcLean/Impl/ISA/Spend/LegacyHashModeFour.lean)
reach successful returns on the four binaries with clear flags.
The final bytes are 0, 1, 2, 3, 0x81, 0x82, 0x83 and 0xff. Each
example selects input two with four outputs present. With a zero
scalar and byte 0x83, the same four callers reject. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashModeFour`.

[The two-push btcd theorem](../../BtcLean/Impl/ISA/Spend/KeyHashTwoPushGo.lean)
allows any twenty-byte P2PKH commitment. When the pushed key hashes
to a different value, both callers return a non-nil error with code
21 before CHECKSIG. The [RV64](../../BtcLean/Impl/ISA/Spend/KeyHashMismatchRV64.lean)
and [x86-64](../../BtcLean/Impl/ISA/Spend/KeyHashMismatchX86.lean)
witnesses retain the actual comparison and error returns. This case
uses the script-only caller. The matching branch uses the verifier
layout with the selected transaction. Neither branch assumes a key
parse, a signature parse or a particular method byte. The theorem
requires clear flags, two complete nonempty data pushes, an ordered
coin list and membership in a block within the weight bound. Replay
with `lake build BtcLean.Impl.ISA.Spend.KeyHashTwoPushGo`.

[The four-way continuation](../../BtcLean/Impl/ISA/Spend/KeyHashTwoPushPaths.lean)
handles the two failures that precede a signing call. A [mismatching
hash](../../BtcLean/Impl/ISA/Spend/KeyHashMismatchFour.lean) leaves
the two original operands for cleanup. Both Core verifiers then
report EQUALVERIFY (11). A [matching malformed
key](../../BtcLean/Impl/ISA/Spend/KeyHashShapeFour.lean) reaches
CHECKSIG and the false item instead. Both verifiers report status
2. The [four observations](../../BtcLean/Impl/ISA/Spend/KeyHashFourObserved.lean)
use the same returned states as their paths, including the saved
registers, return addresses, nil tests and two verifier registers.
For a recognized matching key, the continuation still has to prove
the actual signing or parser path and deliver all four public
returns for the same selected input. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashTwoPushPaths`.

[The two-push theorem](../../BtcLean/Impl/ISA/Spend/KeyHashLaxFour.lean)
accepts arbitrary bytes in each of two complete data pushes
of 1 to 520 bytes, with any twenty-byte P2PKH commitment. It
uses clear flags, a transaction in a block within the weight
limit, the ordered spent coins, a selected input and its coin,
and faithful representations of the crypto objects. It retains
the existing runtime and crypto contracts. It requires no key,
DER, scalar or hash-type validity premise.

The actual last byte and output count choose the signing rule.
[Parser failures](../../BtcLean/Impl/ISA/Spend/KeyHashLaxRejections.lean)
can return from btcd before hashing. Core computes the digest
before checking the key, then parses the signature if the key
succeeds. [Successful parses](../../BtcLean/Impl/ISA/Spend/KeyHashLaxParsed.lean)
use both measured fields, even on scalar errors. In each case
the same four states witness the returned booleans and caller
results for every x86-64 Core writer scratch assignment. Core reports status 11 on a hash mismatch, 2 on a false
signature result and 0 on success.

[Four full-size examples](../../BtcLean/Impl/ISA/Spend/LegacyHashLaxFour.lean)
use a regular ALL signature, a missing-output SINGLE signature,
the group order and a malformed length. The first two pass,
and the last two fail. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashLaxFour`. This
theorem leaves other unlocking programs, nonzero machine flags
and the remaining RV64 Sail comparisons open.

[The four-caller theorem](../../BtcLean/Impl/ISA/Spend/KeyHashTwoPushFour.lean)
uses the actual last signature byte. The method and input index
select either the missing-output SINGLE rule or the regular
signing path. The latter includes NONE, present SINGLE, default
modes, ANYONECANPAY and combinations with unused bits. The proof
covers both outcomes with clear flags, two nonempty pushes and
a twenty-byte P2PKH commitment. It uses a transaction in a block
within the weight limit, ordered coins, a selected input and coin,
and faithful crypto objects. Only a matching parsed key and a
nonempty signature body require strict DER. No assumption bounds
the values of either scalar. The four public states witness the
verdict and distinguish the two Core error statuses for every
admitted x86-64 scratch assignment. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashTwoPushFour`.

[SIGHASH_ALL](../../BtcLean/Impl/ISA/Spend/KeyHashTwoPushAll.lean)
and [missing-output SINGLE](../../BtcLean/Impl/ISA/Spend/KeyHashTwoPushSingle.lean)
now instantiate the four public paths for every twenty-byte
commitment and every pushed key. Each statement needs a transaction
in a block within the weight limit, ordered spent coins, the selected
input and coin, two nonempty pushes, a P2PKH output, clear flags,
the specified final signature byte and faithful crypto objects.
If the key matches and parses, a nonempty signature body must be
strict DER. A key parse failure allows any body. A method byte by
itself is also covered. The two method-specific continuations
supply checked parser or signature paths ending at the same states
used for the four caller observations. Every x86-64 writer scratch
assignment is admitted on ALL. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashTwoPushAll BtcLean.Impl.ISA.Spend.KeyHashTwoPushSingle`.

The [ordinary Core agreement](../../BtcLean/Impl/ISA/Spend/KeyHashAllCoreAgreement.lean)
uses the same selected input, ordered coins and signature on both
architectures. It covers a weighted transaction, clear flags, two
unlocking pushes, a matching parsed key, method one, and two 32-byte
signature fields with nonzero initial bytes below the group order.
Both linked paths compute the digest and return the independent
Script result under the same faithful crypto representation.

The [joint witnesses](../../BtcLean/Impl/ISA/Spend/KeyHashAllCore.lean)
read x10 and RAX after the checked returns. They also recover the
saved registers and read both 32-bit status words. The x86-64 path
allows every measured family of private scratch responses. The
[two examples](../../BtcLean/Impl/ISA/Spend/LegacyHashAllCore.lean)
use one concrete object representation and the same 172-byte
message. The signed input returns one and status zero. The changed
signature returns zero and status two. Replay the examples with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashAllCore`.

The [four parsed returns](../../BtcLean/Impl/ISA/Spend/KeyHashPairAgreement.lean)
share the same selected input, ordered spent coins, two unlocking
pushes and matching P2PKH key. The block meets the weight limit, the
flags are clear and SINGLE selects an absent output. Both 32-byte
signature fields have nonzero leading bytes and values below the
group order. [The field proof](../../BtcLean/Impl/ISA/Spend/KeyHashParsedPair.lean)
supplies the common parser facts. The verdict stays unconstrained
until the independent signature check.

[All four paths](../../BtcLean/Impl/ISA/Spend/KeyHashSinglePairFour.lean)
use the stated runtime and crypto contracts. Each Core path needs a
faithful representation for points and signature objects. The
[return witnesses](../../BtcLean/Impl/ISA/Spend/KeyHashPairReadbacks.lean)
read the btcd nil-error tests and Core return bits. Core writes zero
to the error slot on acceptance and two on rejection. In the
[paired examples](../../BtcLean/Impl/ISA/Spend/LegacyHashPairFour.lean),
both signatures parse and the key commitment matches. Only the first
signature passes ECDSA. The concrete encoding witnesses the service
laws and leaves the library internals outside this proof.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashPairFour`.

The [ordinary parser failures](../../BtcLean/Impl/ISA/Spend/KeyHashAllRejections.lean)
use a matching key of recognized shape, method one and clear flags.
The two btcd paths take the parser error branch before hashing.
Both Core paths serialize the transaction and return its digest
before rejecting. The theorem relates all four public results to
the same input and the same independent Script verdict.

In [one example](../../BtcLean/Impl/ISA/Spend/LegacyHashAllRejectedFour.lean)
the generator key parses but the signature has only the method
byte. In the other the signature body parses but the key fails.
The Go callers receive non-nil errors. The Core callers recover
their saved registers, a zero result and error two. Replay with
`lake build BtcLean.Impl.ISA.Spend.LegacyHashAllRejectedFour`.

The [four parser-failure returns](../../BtcLean/Impl/ISA/Spend/KeyHashSingleRejections.lean)
use a key of recognized shape that matches the locking commitment. The
selected SINGLE input has no corresponding output. Either the key
fails SEC1 parsing, or the first push contains only the hash method.
In both cases btcd returns error 10 from Execute before hashing. Core
returns the legacy digest one, calls the verifier and returns error two
from VerifyScript. This theorem uses clear flags, ordered spent coins
and block weight bounds. It makes no assumption about a signature verdict.

`SingleRejections` retains the original constructor and parser paths.
`SingleRejectReadbacks` extracts both btcd return instructions from
the checked CHECKSIG steps and both Core returns from the selected
checker calls. The [two third-input examples](../../BtcLean/Impl/ISA/Spend/LegacyHashRejectedFour.lean)
use a valid generator key with an empty signature body and an invalid
compressed key with a parseable DER pair. Each includes the Script
verdict, the four path proofs and the four register observations.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashRejectedFour`.

The [four malformed-key rejections](../../BtcLean/Impl/ISA/Spend/KeyHashBadShape.lean)
start with a matching HASH160 commitment, two nonempty unlocking
pushes, ordered coins and clear flags. The selected input belongs to
a transaction in a block within the weight limit. A key must have 33
bytes for tag 2 or 3, or 65 for tag 4, 6 or 7. Every other combination
makes `scriptCheck` false. Both btcd executions return a non-nil error
from `Execute`. Both Core executions leave an empty item after CHECKSIG
and return false from `VerifyScript` with `SCRIPT_ERR_EVAL_FALSE` (2).
The theorem uses the existing runtime and cryptographic contracts.
It leaves keys with the expected length and tag open, including
invalid curve points and invalid signatures.

[Four examples](../../BtcLean/Impl/ISA/Spend/KeyHashBoundary.lean)
select input two of three. They cover a one-byte key, two maximum
PUSHDATA4 pushes, a 33-byte key with tag 4 and a 65-byte key with
tag 2. Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four P2PKH rejections](../../BtcLean/Impl/ISA/Spend/KeyHashRejections.lean)
use one valid input index, the ordered spent coins and two legal nonempty
data pushes. With clear flags, a different twenty-byte commitment makes
`scriptCheck` return false. Both btcd fixtures return a non-nil error from
`Execute`. Both Core fixtures return false from `VerifyScript` with
`SCRIPT_ERR_EQUALVERIFY` (11). Core frees both payloads and the array and
skips the null Boolean. The fixtures use their existing layout, runtime
and digest contracts. This branch terminates before signature parsing
or a transaction sighash.
[Two examples](../../BtcLean/Impl/ISA/Spend/KeyHashBoundary.lean)
change the first commitment byte on the last of three inputs, once with
mixed push encodings and once with two 520-byte PUSHDATA4 operands.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four P2PKH comparisons](../../BtcLean/Impl/ISA/Spend/KeyHashComparisons.lean)
associate one Boolean with the selected input and spent coin. Both btcd
stacks hold its Script encoding. Core records it in s0 on RV64 and R13B
on x86-64 for every permitted memcmp return. Changing the first byte of
the commitment changes all four observations. A second matching case
uses two 520-byte PUSHDATA4 pushes. These are comparison results before
signature validation. Replay the [three examples](../../BtcLean/Impl/ISA/Spend/KeyHashBoundary.lean)
with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four P2PKH stack results](../../BtcLean/Impl/ISA/Spend/KeyHashStacks.lean)
use the same selected input and ordered spent coins. Both Core paths
have released their temporary vectors and passed the depth check. Both
btcd paths have compared the digest and commitment. Reading the third
slice from its live pointer and length yields `[1]` on a match and
`[]` on a mismatch. Replay `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`
for a matching commitment and the same example with just its first
byte changed. The EQUALVERIFY branches and CHECKSIG remain separate.

The [four operand pairs](../../BtcLean/Impl/ISA/Spend/KeyHashResults.lean)
come from the same input and ordered coin list. Each btcd stack holds
both operands. Each Core caller holds the computed digest in a local
vector and the commitment begins one byte past its script cursor.
All four paths permit independent scratch contents at each hash call.
The readbacks give the equality condition before the EQUALVERIFY
branches. Replay `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`
for a matching commitment and two maximum-size PUSHDATA4 items.

The [four hash calls](../../BtcLean/Impl/ISA/Spend/KeyHashDigest.lean)
use the same selected input and ordered coins. Each btcd caller
resumes after three explicit crypto responses. Independent scratch
choices still give the same 20 bytes through x10 and x11 on RV64
and RAX and RBX on x86-64. The returned slices match the locking
hash exactly when the independent HASH160 does. Both Core callers
reach their SHA-256 constructors. Stack replacement, comparison
and signature checks are outside this result. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four hash handlers](../../BtcLean/Impl/ISA/Spend/KeyHashHandlers.lean)
start with the key above the original key and signature. The two
btcd headers refer to one slice. Core has two disjoint key buffers.
`handlers_four_of_weight` uses the same input and spent coin for all
four paths. The instruction traces end at handler entry. The separate
`stack_after_hash` theorem gives the result the independent interpreter
expects. Replay both the mixed push encodings and two 520-byte pushes
with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

The [four P2PKH prefixes](../../BtcLean/Impl/ISA/Spend/KeyHashFour.lean)
start from the same selected input and spent coin with flags clear.
Independent Script execution puts the key above the signature, then
duplicates the key. Both btcd engines reach the next Step with three
slots. Both Core interpreters enter OP_DUP with the original two slots.
All four cursors point to OP_HASH160. These results stop before hashing,
signature verification and the spend verdict. The
[last input of three](../../BtcLean/Impl/ISA/Spend/KeyHashBoundary.lean)
exercises a direct push followed by PUSHDATA1 and a 1,050-byte pair
of PUSHDATA4 pushes. Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashBoundary`.

[DupFixture.agree_four_of_weight](../../BtcLean/Impl/ISA/Spend/DupFour.lean)
derives all four linked returns on the same selected input. The
scriptSig is a single direct or prefixed push of 1 to 520 bytes.
The spent script consists of OP_DUP and all flags are clear. Core
makes an independent copy of the item while btcd shares its source.
The independent Script verdict is the truth of the original payload.
The block weight bound supplies the input count bound. Each caller
uses the explicit modeled runtime responses for its binary.

The [closed examples](../../BtcLean/Impl/ISA/Spend/DupBoundary.lean)
select the last of three inputs with an empty witness. A direct push
of the byte one accepts. A PUSHDATA4 carrying 519 zero bytes followed
by 0x80 rejects as negative zero.
Replay with `lake build BtcLean.Impl.ISA.Spend.DupBoundary`.

[DupFixture.agree](../../BtcLean/Impl/ISA/Spend/DupSpends.lean)
specializes both btcd callers to one selected scriptSig push of 1 to
520 bytes and a scriptPubKey containing only OP_DUP. With all flags
clear, both linked runs return the truth of the same unlocking payload.
The input count fits the 2²¹-slot layout explicitly or follows from
block weight in `DupFixture.agree_of_weight`. Each run uses its own
linked images and the deterministic Go runtime responses.
Replay with `lake build BtcLean.Impl.ISA.Spend.DupSpends`.

The [Core checker](../../BtcLean/Impl/ISA/Core/CheckerFields.lean)
uses a common layout on RV64 and x86-64. The loader supplies its
virtual table pointer. Offsets 8, 20, 24 and 32 give the transaction,
selected input number, spent amount and a null cache. For a transaction
in a block within the weight limit, [the caller image](../../BtcLean/Impl/ISA/Core/LegacyImage.lean)
uses the coin at the same index. Keeping bytes in `[0x4808,0x4828)`
and `[0x2400000,0x3500000)` recovers that checker, both vector headers,
version, lock time, every input outpoint and sequence, every output
amount and the original unlocking and locking scripts. The
[104-byte inputs and 40-byte outputs](../../BtcLean/Impl/ISA/Core/LegacyLayout.lean)
use separate pools. Each script gets at least 32 bytes, rounded up
to a multiple of 16. The capacity and the external size bias of 29
are separate fields.

[Two examples](../../BtcLean/Impl/ISA/Core/LegacyExample.lean) read
the third input and second output after empty and nonempty scripts.
This layout describes read-only legacy fields. It gives no allocator
provenance, witness data, live execution to the checker, or signature
verdict. Each machine must still preserve the caller bytes and check
its own accesses.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyExample BtcLean.Impl.ISA.Core.LegacyFinality`.

[The input count](../../BtcLean/Impl/ISA/Core/LegacyCount.lean) is one
under ANYONECANPAY and the whole input count otherwise. For any valid
input, the encoded version and canonical count give the start of the
independent legacy preimage. For ordinary P2PKH signing, `records_take`
also covers each prefix through the last input serialized so far. The
machine proofs must still show which bytes reach each writer call.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyCount`.

The [output field reads](../../BtcLean/Impl/ISA/Core/LegacyOutputBytes.lean)
connect an eight-byte amount copy and a measured script argument
to the original output. The output array and script pool occupy
separate regions. Even an empty script therefore uses the external
prevector representation with a size field equal to its length plus
29. Each caller must still establish the actual copy and pointer.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyOutputBytes`.

The [outpoint prefixes](../../BtcLean/Impl/ISA/Core/LegacyRecordPoint.lean)
use the original input position in method one. The signing projection
retains each outpoint and sequence, inserts the processed script at
the selected index and clears the other scripts. A writer reading the
[represented input](../../BtcLean/Impl/ISA/Core/LegacyOutpoint.lean)
gets the 32-byte transaction ID directly. Four-byte copies of the output
number and sequence give their wire encodings. The linked callers must
establish the pointer, actual copies and buffer updates separately.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyOutpoint BtcLean.Impl.ISA.Core.LegacyRecordPoint`.

The [x86-64 indexed script scan](../../BtcLean/Impl/ISA/X86/VerifyUnlockIndexedScan.lean)
carries the original checker index independently of R14. Both
[checked passes](../../BtcLean/Impl/ISA/X86/VerifyUnlockScanWalk.lean)
read every token and check the empty suffix. The earlier caller uses
the equal-index special case. This result starts at the scanner head.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockScanWalk`.

[Regular signing with lax DER](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxRegular.lean)
and [missing-output SINGLE](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxSingle.lean)
reach the x86-64 public result for a matching parsed key under
clear flags. The signature layout can include empty fields,
arbitrary leading zeros, extended lengths and trailing bytes.
The [regular witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxRegularWitness.lean)
covers every writer scratch family. The
[SINGLE witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxSingleWitness.lean)
uses the special digest. Both preserve the actual caller, status
and Boolean through the existing service contracts.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockLaxRegularWitness BtcLean.Impl.ISA.X86.VerifyUnlockLaxSingleWitness`.

[The x86-64 lax parser](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxTrace.lean)
reaches the two measured slots under every admitted initialization
reply. An oversized field selects the reset branch. An out-of-range
value in a fitting field reaches reset after a failed compact call.
The [verifier return](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxVerified.lean)
uses the original key and digest, normalization and verification
responses under the existing representation contract. The witness
includes the actual compact calls and their replies. The claims
end at the checker.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockLaxVerified BtcLean.Impl.ISA.X86.VerifyUnlockLaxResult`.

[The x86-64 scalar scans](../../BtcLean/Impl/ISA/X86/EvalPubKeyLaxFill.lean)
start at +83 and use the two measured INTEGER offsets. Both loops
remove every leading zero. A field with at most 32 significant
bytes leaves those bytes right-aligned in its slot. An oversized
field skips its copy. A genuinely empty second field bypasses
the copy and uses +761 or the +367 reset branch directly. The
[separate compact call](../../BtcLean/Impl/ISA/X86/EvalPubKeyLaxCall.lean)
checks the same +782 return link from both +761 and +848.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPubKeyLaxFill BtcLean.Impl.ISA.X86.EvalPubKeyLaxCall`.

[The x86-64 malformed signature return](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxFailure.lean)
retains the original shortened operand under every initialization
response. If key parsing succeeds, syntax failure returns zero
through the measured guard and RET. A failed key takes its direct
return. Both [regular signing](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxRejectRegular.lean)
and [missing-output SINGLE](../../BtcLean/Impl/ISA/X86/VerifyUnlockLaxRejectSingle.lean)
then reach the original public error return under clear flags.
Each scratch family has a witness. Scalar overflow after
successful parsing is a separate case.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockLaxRejectRegular BtcLean.Impl.ISA.X86.VerifyUnlockLaxRejectSingle`.

[The x86-64 lax headers](../../BtcLean/Impl/ISA/X86/EvalPubKeyLaxHeaders.lean)
start at +83 with a bounded signature body. They check the SEQUENCE
tag and its short or extended length, followed by both INTEGERs.
Successful syntax gives the original offsets and lengths at +271,
including zero lengths and leading zeros. Malformed syntax returns
zero at the +416 epilogue. Scalar handling and RET are separate.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPubKeyLaxHeaders`.

[The x86-64 INTEGER readers](../../BtcLean/Impl/ISA/X86/EvalPubKeyLaxInteger.lean)
use the original checked cursor at +131 or +204. Both reject a
missing or incorrect tag, a missing length, a truncated length or
an invalid payload span. Both preserve the original caller and
allow empty content. The second reader also preserves the first
field's offset and size. The claims start after the sequence header.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPubKeyLaxInteger`.

[The x86-64 lax length scans](../../BtcLean/Impl/ISA/X86/EvalPubKeyLaxLengthParsed.lean)
start at the checked comparisons of a nonempty length field.
Each scan consumes leading zeros within the signature. If no
digits remain, the payload is empty. One to three digits feed
the actual shift and add loop, then the remaining span check.
Wider fields go directly to the failure epilogue. These blocks
require the caller to have already checked the length field span.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthParsed`.

[The x86-64 encoding checks](../../BtcLean/Impl/ISA/X86/EvalConsensusGate.lean)
take the zero-extended Core consensus word. Policy masks stay clear
during deletion, both encoding calls and the false CHECKSIG result.
With DERSIG enabled, the two measured signature pointers pass to
IsValidSignatureEncoding through the +163 link. A false return writes
SCRIPT_ERR_SIG_DER (23) and the guarded epilogue restores the caller.
These blocks require their entry registers and check both returned
bits separately. The strict predicate and the full caller are separate
obligations.

[The x86-64 strict signature blocks](../../BtcLean/Impl/ISA/X86/EvalStrictSize.lean)
check the size, outer header, lengths and both INTEGER tags, signs
and padding. Each conditional load uses its actual byte address.
The last padding test shifts DL to select the high bit of the
second byte. At +33 the epilogue requires the matching guard and
returns through the saved link. These block facts have separate
entry conditions.

The [signature prologue](../../BtcLean/Impl/ISA/X86/EvalEncodingSave.lean)
preserves RDX at +18 through all six pushes. The original
signatureSave conclusion follows by retaining the vector and flags.
[The x86-64 strict predicate](../../BtcLean/Impl/ISA/X86/EvalStrictPredicate.lean)
joins all size, field and sign branches on the input range. For a
nonempty signature push the returned bit equals the independent
strict DER rule on all bytes before the method. The proof requires
the measured range, stack space and caller link, plus separation of
the guard spill from the signature and TLS. It stops at the helper's
RET before the caller consumes that bit.

[The x86-64 encoding return](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagSignature.lean)
starts at CHECKSIG +648 with both nonempty pushes, loaded helper
images and the consensus flag word. Reads of the original vector
supply the signature range for the DERSIG branch. The checked
nested return consumes the exact DER bytes. Either branch restores
the six saved registers and +662 link. Failure records error 23
at the original status address. The path to +648, further key
checks and public return are outside this statement.

[Both x86-64 encoding paths](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagChecked.lean)
use the same two-slot input and consensus word. From +648 the
actual failed signature encoding return skips the public-key test,
checks the inline script length and returns to +13704. EvalScript
recovers the empty alternate stack and enters cleanup at +1344.
Success passes the measured second vector and flags to the key
helper and returns to +685. Both paths keep the original main
stack. These claims require the live saved frame and code at entry.
They stop before public cleanup or the virtual checker call.

[The checked x86-64 DER failure](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagEither.lean)
uses the saved caller and reader bounds from the supplied +648 frame.
A rejected encoding frees the twenty-byte reader, checks the guard
and restores the caller at VerifyScript +523 with status 23. Both
main-stack slots remain live. Verifier cleanup and the virtual
checker call on the successful branch remain separate.

The [x86-64 consensus caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagCaller.lean)
places the full flag word in RCX and the witness header at RDX.
The [ordered loader](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagLoader.lean)
maps the strict DER image and preserves both header cursors. They
encode witness emptiness only. These checks cover the initial layout
before VerifyScript executes.

[The consensus unlocking call](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagUnlock.lean)
starts with the checked script page and witness header. Only the
SIGPUSHONLY and MINIMALDATA masks must be clear to reach the
original two-push execution. The first RET returns to +324 with
the same payloads. The P2SH backup decision follows separately.

[The first x86-64 P2SH branch](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagSelect.lean)
uses the consensus mask saved by VerifyScript. The measured
first return retains both live operands in a full two-slot
array. The disabled path reaches +408 directly. The enabled
path reaches the allocator with a +1302 link and a 48-byte
request. Allocation and the subsequent copies are separate.

[The x86-64 saved stack allocations](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagAllocate.lean)
use the +1302 and +1342 links with the actual sizes. The first
response reserves both headers. The second reserves storage for
the original signature after its header is cleared. The same
payload site uses the destination cursor to distinguish the two
slots, even at equal lengths. No payload copy is asserted yet.

[The x86-64 backup loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupItem.lean)
copies a one-byte push inline and uses the resolved memmove
service for lengths 2 through 520. [Both P2SH branches](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupEither.lean)
reach VerifyScript +408 with the original signature and key.
The set bit saves both items even for a P2PKH locking script.
The clear bit leaves the backup empty.

[The second EvalScript call](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupHashComplete.lean)
carries the full consensus flag word through OP_DUP and OP_HASH160.
The linked SHA-256 and RIPEMD-160 constructors run against the
pinned code. Each modeled Write and Finalize call has independent
scratch. [The literal push](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupCommitmentPath.lean)
places the 20-byte commitment above the digest. A separate call
with clear flags supplies [equal external reads](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupLiteralSource.lean)
of the installed scripts. The active stack, backup and saved
frames still belong to the original caller.

[Backup.compareCommitment](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupComparePath.lean)
starts at Core's x86-64 VerifyScript entry for two complete,
nonempty scriptSig pushes and the exact P2PKH scriptPubKey.
It allows arbitrary initial memory and either witness emptiness
bit. With the successful allocation, copy, sized delete and hash
contracts, every admissible memcmp result, scratch and volatile
register choice reaches EvalScript +17868. After OP_EQUALVERIFY
releases both operands, R13B is one exactly when HASH160 of the
second push equals the commitment. Acting on that bit, executing
OP_CHECKSIG and returning a public verdict remain outside this
claim. [Reproduce the inputs](#reproduce-the-inputs) and replay
with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupComparePath`.

[The flagged OP_EQUALVERIFY test](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupBooleanTest.lean)
publishes the empty vector on mismatch and a one-byte true vector
on equality. Both cases preserve the caller's registers in memory,
the witness pointer and the conditional P2SH copy. The original
signature and key stay in their own slots.

* [A mismatch](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupBooleanExit.lean)
  writes error 11 and releases the empty reader at capacity 20.
  EvalScript checks its guard, restores the locking caller and
  returns zero at VerifyScript +523. The empty third slot has a
  null pointer. VerifyScript still owns the live stacks.
* [A match](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupPopMatch.lean)
  releases the one-byte Boolean, passes the depth check and reads
  opcode 172. [The checked call](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupSigCall.lean)
  passes both operands, the original checker pointer, all 25 locking
  bytes and the full consensus flag word to EvalChecksig.

[Backup.verifyCommitment](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupVerifyPath.lean)
selects this outcome directly from HASH160 under the same allocation,
copy, sized delete, hash and comparison contracts. The theorem stops
before signature evaluation or a public VerifyScript return.
[The witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockFlagBackupVerifyWitness.lean)
uses an admissible memcmp reply for the actual arguments after all
four hash calls. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupVerifyWitness`.

[The flagged mismatch return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMismatch.lean)
connects the +523 error path to the public VerifyScript RET for
every consensus flag word. It uses the selected transaction input,
the corresponding coin and the emptiness of that input's witness.
With two complete nonempty pushes and the exact P2PKH script,
a mismatching HASH160 gives `Script.scriptCheck = false` and the
same rejection from the Core x86-64 invocation. The proof uses
the hash and comparison contracts above. No signature check runs.

[The P2SH branch](../../BtcLean/Impl/ISA/X86/VerifySavedPairRoute.lean)
selects the saved destructor or skips the empty backup. The
enabled branch releases the two saved payloads at their measured
sizes, then their 48-byte header array. Both paths reach +750.
[The main destructor](../../BtcLean/Impl/ISA/X86/VerifySavedPairReturn.lean)
releases the two active payloads, skips the null third pointer
and releases the 96-byte array. Each delete uses the concrete
responder. The public RET restores the caller and returns zero
with error 11 at `0x5000`. The caller memory is still a parameter
of this theorem. Replay [the return witness](../../BtcLean/Impl/ISA/X86/VerifySavedPairWitness.lean)
with `lake build BtcLean.Impl.ISA.X86.VerifySavedPairWitness`.

[The loaded mismatch return](../../BtcLean/Impl/ISA/X86/VerifySavedPairWeight.lean)
uses the legacy image of the selected transaction, index and coin
as the caller memory. Under the block weight bound and the same
two-push and mismatch hypotheses, `Backup.loadedPair_of_weight`
recovers the installed scripts and checker fields by reading this
entry. `Backup.rejectCommitment_of_weight` proves rejection for
every admitted invocation on this entry.
`Backup.existsRejectedCommitment_of_weight` extracts a path from the
comparison to a public return with the callee-saved registers restored.
Use the universal theorem to tie that path to the loaded caller.
The mismatch exits before the linked checker method is called.

[The matching call](../../BtcLean/Impl/ISA/X86/VerifySavedPairHeaderRoute.lean)
carries all 32 consensus bits into EvalChecksig and copies the
25 locking bytes into its inline scriptCode. The signature builder
uses the actual length from the first of the two active vectors.
It inserts a direct marker through 75 bytes, a PUSHDATA1 header
through 255 and a PUSHDATA2 header through 520. The linked insertions
use the modeled zero-length memmove reply for each empty suffix.

[The saved caller](../../BtcLean/Impl/ISA/X86/VerifySavedPairCheckCaller.lean)
retains the original reader allocation, empty alternate stack, both
saved frames and the conditional P2SH copy. `Backup.reachHeader`
connects the caller to the capacity test. `Backup.existsHeader` extracts
a witness from the comparison onward. For at most 27 signature bytes,
execution reaches the builder at +133. For longer
signatures it reaches +480. The signature check has yet to run.

[The matching builder return](../../BtcLean/Impl/ISA/X86/VerifySavedPairPushRoute.lean)
loads the first stack payload and copies the entire signature,
including its hash type. Direct storage handles up to 27 bytes.
The grown branch resolves malloc with the actual capacity request,
copies the old header and returns from the linked growth routine.
[The allocation proof](../../BtcLean/Impl/ISA/X86/VerifySavedPairBodyStorage.lean)
keeps the returned range disjoint from the reader, both active
payloads and the entire optional P2SH backup. The modeled services
include successful allocation and the zero-length suffix shifts.

The builder returns to EvalChecksig +539 with both script objects,
the original flags in R13, the two live vectors and the saved
caller. `Backup.reachPush` quantifies over the earlier hash and
comparison responses. `Backup.existsPush` produces a concrete
return at that boundary. FindAndDelete and encoding follow it.

[The matched encoding check](../../BtcLean/Impl/ISA/X86/VerifySavedPairEncodingRoute.lean)
starts with the same two pushes and P2PKH commitment. FindAndDelete
keeps the full 25-byte locking script unless the signature push
matches the 20-byte commitment push. In that case the returned
script contains four bytes. The direct size is read back on both
paths. An external signature object requires a modeled free of
the buffer from the original measured allocation.

[The encoding request](../../BtcLean/Impl/ISA/X86/VerifySavedPairEncodingRequest.lean)
retains both active vectors, the actual flags, the conditional
backup, the reader allocation and both saved return frames. With
DERSIG set, the measured predicate inspects the signature body
before the hash type. A non-strict body returns to VerifyScript
+523 with error 23. The complementary branch reaches EvalChecksig
+685 after the key encoding check. Neither endpoint establishes a
signature verdict.

[The flagged DER rejection](../../BtcLean/Impl/ISA/X86/VerifySavedPairDerReject.lean)
continues the failing encoding branch through the public VerifyScript
return. Two complete nonempty pushes and a matching commitment reach
the measured DER check. With DERSIG set and the signature body failing
that check, both Script and the machine reject. No signature checker
verdict is required. The other consensus flags and witness emptiness
come from the same installed caller.

[The two active operands](../../BtcLean/Impl/ISA/X86/VerifySavedPairFailureFinish.lean)
survive the conditional P2SH releases. The main destructor releases
the signature and public key in order, then the full four-slot array.
The existing sized-delete service resumes each call at the pushed
link. The guard and original saved ABI registers survive. Under the
[block weight bound](../../BtcLean/Impl/ISA/X86/VerifySavedPairDerWeight.lean),
the loader recovers the selected transaction, amount, input index
and scripts on the same caller. In `Backup.existsReachedDer_of_weight`,
[`ReachedComparison`](../../BtcLean/Impl/ISA/X86/VerifySavedPairPrefix.lean)
and `DerReturn` share the same pointers and machine states. One execution
starts with the installed scripts and witness header and returns to
0x5000 with RAX zero and status 23. A successful encoding still requires
the signature checker and its continuation.

[The flagged method call](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodCall.lean)
continues from the same successful encoding return. The caller
loads the checker pointer, its address point and its relocated
method slot. The indirect CALL pushes EvalChecksig +716. The
checker receives the two live operands, the post-deletion script
and the base version. R13 still contains the original flag word.

[The key shape branch](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodRoute.lean)
reads the endpoints and first byte of the original public key.
The measured shape selects the copy at +122 or the failure at
+91. On failure [the checked method return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodReturn.lean)
resumes the helper at +716 with RAX zero. This result preserves
the saved stack, reader and both caller frames. It stops before
EvalChecksig consumes the result.

[The matching key branch](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodCopy.lean)
starts at +122 with the original unlocking key. The checker copies
the key into its local buffer and retests its tag. It then allocates
the full signature length.
[The signature copy](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodTransfer.lean)
uses a single store for one byte and the resolved memmove service
for longer inputs. Both paths preserve the optional P2SH backup.

[The linked hash call](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodHashSelected.lean)
receives the selected transaction, input index, amount, active script
and original hash type. R13 points to the shortened signature. The
[expected verdict](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodHashAgreement.lean)
uses these arguments, the local key, the saved consensus word and
the actual witness cursors. For a matching commitment, supported key
shape and signature passing the selected DER rule, it equals Script
on that input. This equality concerns the request at SignatureHash
entry. The next step follows the decision inside that call.

[The signing decision](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodDecision.lean)
reads the selected input and actual method. A SINGLE method also
checks the output count. A missing output takes the constant path
at +2143. The other branch reaches the serializer at +171.

[The short return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodDigestSingle.lean)
loads the pinned constant and stores its 32 bytes in the caller's
buffer. The checked return resumes the checker at +393 with the
same restored signature and key. The verifier's saved frames,
flags, witness and P2SH backup survive. The expected test at this
return agrees with Script. The signature verifier still has to run.

[The regular branch](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodVersion.lean)
calls the linked writer constructor and passes the selected version
to the first write. The method byte determines whether the count
covers all inputs or just the selected one.
[The count return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodCountWeight.lean)
retains the same caller and P2SH copy. For every admitted first
reply and every choice of scratch bytes, the writer holds the exact
preimage prefix through that count.

[The input loop](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodInputs.lean)
keeps the selected method, index and caller through all input rows.
The output loop uses the same writer. After the lock time and full
method word, the\n[receiver](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodMessage.lean)
holds the complete signing preimage at SignatureHash +1045.

[The digest return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodRegular.lean)
links both Finalize replies, the intervening reset and Write, and the
checked epilogue. All service scratch choices preserve the original
caller, flag word and P2SH backup. At the checker return the 32 bytes
read through RAX agree with the independent digest. The expected test
uses those bytes and the restored operands. It still needs the linked
signature verifier and the public return.

[The digest return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodDigestWeight.lean)
uses the last signature byte for all 256 signing methods, including
the missing output case. The linked verifier passes the copied key
to its SEC1 service with that digest still live.
[Both replies](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodKeyWeight.lean)
keep the original caller and P2SH backup. A failed parse returns
zero to the checker at +432 and implies rejection in Script. A
successful parse passes the shortened signature to the linked DER
routine.

[The DER return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodParsedPair.lean)
covers a parsed key and two unpadded, in-range 32-byte fields. Each
compact, normalization and verification call has a reply under the
existing object and service contracts.
[The verifier](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodVerifyWeight.lean)
receives the digest of the same input at RDX. It restores the original
checker at +432 and returns its signature result in AL. Combining AL
with the saved witness condition gives the flagged Script verdict.

[The x86-64 public return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodPublicWeight.lean)
continues that execution through EvalScript and VerifyScript. The
transaction belongs to a weight-bounded block. The input and its coin
select a two-push P2PKH spend with a matching, parsed key. Each DER
integer has 32 unpadded bytes and lies below the group order. DERSIG
requires a strict body, and WITNESS requires P2SH. The theorem uses
the existing runtime and verification contracts and the `Faithful`
representation of parsed objects.

`reachVerifiedReturn_of_weight` covers every permitted reply.
`existsVerifiedReturn_of_weight` exhibits one execution for each
choice of `LegacyScratch`. Both regular digests and SINGLE without
a corresponding output reach the same checker. A false result
reports EVAL_FALSE (2). On a true result, the P2PKH length and
OP_DUP rule out the two alternate templates. An unexpected witness
reports 42. Otherwise Core accepts with status zero. The checked return at
`0x5000` restores the callee-saved registers and thread base. RAX
reports the selected `scriptCheck` result.

[The x86-64 parser cases](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodLaxPublic.lean)
extend this return to both parser outcomes. The key must match the
commitment and have the length its tag requires. With DERSIG set,
the signature body must pass the earlier strict encoding check.
A failed SEC1 key parse or a failed lax DER parse
[returns false](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodLaxRejectWeight.lean).
On success [the measured fields](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodLaxReturn.lean)
include the actual padding and lengths, even when parsing resets
a scalar. For each `LegacyScratch`, `existsSignatureReturn_of_weight`
connects the selected digest and parser result to the checker byte,
the return value in RAX and the final status in caller memory.

[The x86-64 Core return](../../BtcLean/Impl/ISA/X86/VerifySavedPairShapePublic.lean)
combines these cases for two nonempty pushes. Given the block
weight bound, the selected input and coin, one coin per input
and WITNESS implying P2SH, `existsPairReturn_of_weight` loads
the same transaction and flags for each branch. A hash mismatch
returns status 11 before any encoding check. A DERSIG violation
returns 23 before Core checks the public key. A wrong key length
or tag [returns 2](../../BtcLean/Impl/ISA/X86/VerifySavedPairShapeWeight.lean)
before the digest and parser calls. A failed signature test also
returns 2. A successful test yields 42 for an unexpected witness
and zero otherwise. For every `LegacyScratch` and faithful parser
representation, RAX holds the flagged Script decision and the
caller reads the first failure or success from the status word.

[The flagged helper return](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodExit.lean)
starts from the malformed-key method rejection. The consensus
mask skips NULLFAIL. EvalChecksig writes zero to the result byte,
checks the guard and returns one to EvalScript +13704.
[The two releases](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodEmpty.lean)
consume the original key and signature in that order.

[The depth check](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodDepth.lean)
uses the reached EQUALVERIFY frame and the 20-byte commitment
length. The interpreter publishes one empty vector, retains its
four-slot array and releases the reader through the existing
sized-delete service. [The interpreter RET](../../BtcLean/Impl/ISA/X86/VerifySavedPairMethodEval.lean)
restores the actual locking caller at VerifyScript +523 with RAX
one, status zero and the optional P2SH backup intact. These four
conditional proofs stop before the verifier tests the final item.
They still need composition with the flagged input and the public
false return.

[The x86-64 regular examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockRegularExamples.lean)
select the third input and use the measured signing method through
the public return. The strict zero-scalar example uses
SINGLE with ANYONECANPAY. The two empty bodies exercise NONE and
present-output SINGLE without isolation. Every writer scratch
choice admits a return with status two and restored registers.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockRegularExamples`.

[The x86-64 regular rejection](../../BtcLean/Impl/ISA/X86/VerifyUnlockRegularRejection.lean)
uses the original checker and actual key parser reply. A matching
key of the recognized shape that fails parsing returns directly.
A parsed key with just a method byte takes the empty DER branch.
Both checked paths reach the original caller at `0x5000` with the
same rejection as Script.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockRegularRejection`.

[The x86-64 strict regular verdict](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictRegularWitness.lean)
passes the real digest at +393 to the two field scans and the
existing compact and ECDSA services. The measured public return
restores the caller and gives status zero or two according to the
Script verdict. The theorem retains the weight bound, actual key
parse, matching hash and faithful field representation.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockStrictRegularWitness`.

[The x86-64 regular return](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeDigestReach.lean)
uses the original result slot for Finalize, the linked Reset, a
32-byte Write of the first digest and a second Finalize. Every
writer retains independent scratch. The actual +1107 guard and RET
restore the caller at +393 with the original key, shortened signature
and independent digest. The theorem compares the computed test with
Script before resuming signature verification.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestReach`.

[The x86-64 signing trailer](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeTrailerWritten.lean)
copies the lock time and original four-byte method from the measured
transaction and caller. The two checked calls restore their caller at
+1013 and +1045. The [examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeMessageExamples.lean)
observe 90, 162 and 190 bytes for methods 0x81, 2 and 3. The claim
ends before either Finalize response.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeMessageExamples`.

[The x86-64 output loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeOutputWalk.lean)
uses each actual amount, CompactSize and script write. A blank
takes the inline zero-size branch and skips payload and cleanup.
The original position and effective count determine each advance.
The [reached prefixes](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeOutputsExamples.lean)
contain 154 bytes for NONE and 182 for present SINGLE, before lock
time and the signature method. Every writer keeps its own scratch.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsExamples`.

[The x86-64 output amount](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeOutputFirst.lean)
uses the measured count, selected index and SINGLE flag. Earlier
SINGLE positions build a 40-byte local blank with an all-ones amount
and a zero inline length. Other positions use the original output
row. The active call retains the appropriate +2031 or +2089 link and
submits the eight measured bytes before processing the script.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputFirst`.

[The x86-64 effective output count](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeOutputCountReach.lean)
comes from the saved mode and either the selected input index or the
original vector length. NONE returns to +981 with a zero count. Other
ordinary modes return to +1929 with R12 holding the measured count. The
[examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeOutputCountExamples.lean)
check 154 bytes on both paths, including SINGLE with three effective
positions from four original outputs. No output record is submitted yet.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCountExamples`.

[The x86-64 regular input loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeInputsReach.lean)
consumes the measured count and chooses the original source row at each
position. Unselected rows submit an empty script and, for NONE and SINGLE,
a zero sequence before the direct return to the outpoint loads. Each
writer has its own scratch. The [NONE example](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeInputsExample.lean)
selects index two and checks the 153-byte prefix at +960 before outputs.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeInputsExample`.

[The x86-64 isolated input](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeIsolated.lean)
uses both checked script scans and submits the selected sequence from
the same original row. Five independent scratch memories cover the
record's writes. The [0x81 example](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeIsolatedExample.lean)
uses original index two, reaches +960 with R14 equal to one and checks
71 bytes against the signing preimage before processing outputs.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeIsolatedExample`.

[The x86-64 first outpoint](../../BtcLean/Impl/ISA/X86/VerifyUnlockModePointReach.lean)
uses the original table and the 104-byte stride on either branch. The
[isolated 0x81 example](../../BtcLean/Impl/ISA/X86/VerifyUnlockModePointExample.lean)
retains offset 208 for the original third input with cursor zero. Five
independent scratch choices cover the version, count and two outpoint
writes. The context contains the exact 37-byte and 41-byte signing
prefixes at +364 and +392. The next offset store has a separate checked
claim.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModePointExample`.

[Both x86-64 count arms](../../BtcLean/Impl/ISA/X86/EvalLegacyModeCount.lean)
lead to the same CompactSize service. ANYONECANPAY reaches +283
with RBP still holding the mask. The full-vector call reaches +2130
with the measured count in RBP. The [weighted caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeCountReach.lean)
retains the original coin ordering in both cases. For each scratch
choice the [witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeCountWitness.lean)
recovers the exact version and effective count in the receiver before
the first outpoint.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeCountWitness`.

[The x86-64 regular caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeReach.lean)
uses the final signature byte, excludes only missing-output SINGLE
and reaches the linked constructor. Its [first Write](../../BtcLean/Impl/ISA/X86/VerifyUnlockModeWritten.lean)
admits all four KiB scratch choices and buffers the independent
preimage's four version bytes. The saved mode, transaction and
selected script survive at SignatureHash +262, before the count.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockModeReach`.

The [x86-64 writer setup](../../BtcLean/Impl/ISA/X86/EvalLegacyModeSetup.lean)
saves the base type minus two and the ANYONECANPAY bit from the actual
arguments. Its [constructor call](../../BtcLean/Impl/ISA/X86/EvalLegacyModeCall.lean)
retains the bit at offset 64. The separately checked [one-input call](../../BtcLean/Impl/ISA/X86/EvalLegacyIsolatedCount.lean)
and [continuation](../../BtcLean/Impl/ISA/X86/EvalLegacyIsolatedStart.lean)
store a count of one after the call and restore the original input
offset at loop entry. These blocks require a caller and a count return.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalLegacyIsolatedStart`.

The [effective input position](../../BtcLean/Impl/ISA/Core/LegacyInputModes.lean)
selects the original transaction index for ANYONECANPAY. Only that
position carries the signing script. NONE and SINGLE clear other
sequences. The [measured prefix](../../BtcLean/Impl/ISA/Core/LegacyInputProgress.lean)
contains 41 fixed bytes per completed input plus the selected script
once its position has passed. These are codec facts for either target.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyInputProgress`.

The [method-one prefix length](../../BtcLean/Impl/ISA/Core/LegacyRecordLength.lean)
includes 41 bytes per complete input after the version and count.
The processed P2PKH script adds four or 25 bytes once its own
record is complete. This is a serialization identity. Each linked
writer must separately reach that prefix.

The [SIGHASH_ALL output stream](../../BtcLean/Impl/ISA/Core/LegacyOutputStream.lean)
keeps the original amount and script of every output. Its count follows
the last modified input, even when there are no outputs. These byte
identities specify the target for each linked writer.

The [SIGHASH_NONE example](../../BtcLean/Impl/ISA/Spend/LegacyHashNone.lean)
starts with one output and three maximal input sequences. At index
two it signs two earlier zero sequences and the original selected
sequence. Its 162-byte preimage includes a zero output count and
the full method word. This tests signing bytes only.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashNone`.

The [strict zero-scalar example](../../BtcLean/Impl/ISA/Spend/LegacyHashIsolated.lean)
combines ANYONECANPAY and in-range SINGLE. The only signed input
is the original input two. The message ends with the selected third
output, lock time zero and the full four-byte method. Its strict
signature has a zero first scalar, so the independent check fails.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashIsolated`.

The [in-range SINGLE example](../../BtcLean/Impl/ISA/Spend/LegacyHashPresent.lean)
selects input two and signs three of four output positions. Its
190-byte message includes two blank amounts and empty scripts,
then the original selected amount and script. The fourth output
is absent. This tests the signing message only.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashPresent`.

The [output selection](../../BtcLean/Impl/ISA/Core/LegacyOutputModes.lean)
counts zero outputs for NONE and ends at the selected output for
in-range SINGLE. Earlier SINGLE positions encode blank outputs. The
[complete stream](../../BtcLean/Impl/ISA/Core/LegacyOutputProgress.lean)
uses the measured lock time and full method word even when ANYONECANPAY
selects one input. These codec proofs require the caller to supply both
reads and the regularity condition.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyOutputProgress`.

The [last two arguments](../../BtcLean/Impl/ISA/Core/LegacyTrailer.lean)
may occupy different memories. Reading the copied lock time and
the full method word after the outputs completes the independent
method-one preimage. The caller proofs must provide both reads.

[Core's transaction reader](../../BtcLean/Impl/ISA/Core/LegacyReadback.lean)
takes only memory and a header address. It counts the records from the
vector endpoints and reads each script from its prevector. For any
bounded body satisfying `Legacy.BodyAt`, this reconstructs every field
and determines the body uniquely. The
[signing reader](../../BtcLean/Impl/ISA/Core/LegacyEncoded.lean) reads
the checker index and transaction pointer. For a valid input it returns
the independent preimage when the supplied script code uses its ordinary
wire encoding. Missing-output SINGLE gives no preimage and the constant
one regardless of the script object.

[Both P2PKH script forms](../../BtcLean/Impl/ISA/Core/LegacyEncodedKeyHash.lean)
meet the encoding condition. For a transaction in a block within the
weight limit, two pushes and a matching key hash, `agrees_of_weight`
relates the functional signature test to `scriptCheck .none`. It requires
the ordered spent outputs, preserved caller bytes, the two stack vectors
and the processed script. [The btcd comparison](../../BtcLean/Impl/ISA/Core/LegacyEncodedAgreement.lean)
identifies the same digest and ECDSA test on a separate verifier image.
[Examples](../../BtcLean/Impl/ISA/Core/LegacyReadbackExample.lean)
cover empty vectors, a one-MiB script after an empty output script and
SINGLE with ANYONECANPAY on each side of the output count. Linked
execution, access safety and the implementation of the cryptographic
calls remain separate obligations.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyReadbackExample BtcLean.Impl.ISA.Core.LegacyEncodedAgreement`.

[Caller memory](../../BtcLean/Impl/ISA/Core/CallerMemory.lean) is a
byte function indexed by address. A proof can quantify over that
function and instantiate it with the image of one selected transaction.
The original fixtures use the default zero at unassigned addresses.

The [RV64](../../BtcLean/Impl/ISA/RV64/VerifyLegacyLoader.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/VerifyLegacyLoader.lean) split callers
load their original segment tables over an explicit fallback before
installing the scriptSig page. A zero fallback gives each prior caller.
The loader owns the first eight bytes at `0x4800`. Every segment and
the scriptSig page miss both legacy intervals. The
[entry proof](../../BtcLean/Impl/ISA/Core/LegacyLoaderEntry.lean)
checks the two table slots and method text together with the two
script objects and the preserved transaction.

[Both callers](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCallers.lean)
can use the same transaction and supplied spent coin for a selected
two-push input and P2PKH output in a block within the weight limit.
[Boundary examples](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCallerExample.lean)
check one-byte overlaps, the third input, a spent amount wider than 32
bits and both buffers filled to their limits. These checks concern entry
memory. The execution proofs still have to carry those bytes through
the interpreter and establish access permissions for the method.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCallerExample`.

The [legacy btcd records](../../BtcLean/Impl/ISA/Spend/TxRecord.lean)
keep each outpoint, sequence, amount and script slice header. The
[record arrays](../../BtcLean/Impl/ISA/Spend/TxRecordArray.lean) use
96-byte inputs and 32-byte outputs. The selected input can reuse the
script header at `0x4028`. This stripped projection uses a nil witness
header and leaves the script storage to the caller. The
[weight bound](../../BtcLean/Impl/ISA/Spend/TxLimits.lean) covers
the record counts and both script areas. Replay with
`lake build BtcLean.Impl.ISA.Spend.TxRecordArray BtcLean.Impl.ISA.Spend.TxLimits`.

[TxCopy.Buffers](../../BtcLean/Impl/ISA/Spend/TxBuffers.lean)
bounds the two pointer tables and the copied transaction records by
the same stripped transaction limits. [An allocation](../../BtcLean/Impl/ISA/Spend/TxAllocation.lean)
adds access only to its returned data bytes and never adds executable
memory. Even the maximum requests fit without overlap. An empty request
adds no access. The checked callers must still supply the actual calls
and sizes before using these permissions.
Replay with `lake build BtcLean.Impl.ISA.Spend.TxBuffers`.

The [two-script rule](../../BtcLean/Impl/ISA/Spend/SplitPush.lean)
describes the independent evaluator with complete data pushes
in each script. The locking evaluation starts with the unlocking
payloads. The final top and the witness rule decide the result
when the combined stack fits. This is the specification for
the linked transition between the two script calls.
Replay with `lake build BtcLean.Impl.ISA.Spend.SplitPush`.

[Spend.PushExample.agree](../../BtcLean/Impl/ISA/Spend/PushWitness.lean)
instantiates the two btcd runs on input zero of a three-input transaction.
With flags clear and an empty scriptSig, `01 00 4c 01 01` pushes a zero
byte and then a one byte using PUSHDATA1. Both engines return success
at depth one. The `slots` proofs check the slice headers for both
pushes. The `dropReadbacks` proofs check the ignored conversion of
error 28, including the 24-byte value and its 46-byte message.
Replay with `lake build BtcLean.Impl.ISA.Spend.PushWitness`.

[Spend.agree_btcdPushLimit](../../BtcLean/Impl/ISA/Spend/PushLimitBtcd.lean)
checks both btcd entries with WITNESS off for the same selected input
with an empty scriptSig and exactly 1,001 nonempty pushes. Within the
10,000-byte limit, both executions return error 16. The independent
evaluator rejects with `stackSize` for every flag set before testing
the witness. Replay with `lake build BtcLean.Impl.ISA.Spend.PushLimitBtcd`.

[Spend.agree_btcdPushSequence](../../BtcLean/Impl/ISA/Spend/PushSequenceBtcd.lean)
checks both btcd pins against the selected spent coin. With an
empty unlocking script and one to 1,000 nonempty pushes in at
most 10,000 bytes, only the last payload determines stack truth.
The theorem exposes the last token and its Boolean value. A
nonempty selected witness with WITNESS enabled causes constructor
rejection. Otherwise both checked Execute runs return the verdict.
Both entry representations and runtime responses are hypotheses.
Replay with `lake build BtcLean.Impl.ISA.Spend.PushSequenceBtcd`.

[Spend.agree_pushSequenceOverLimit](../../BtcLean/Impl/ISA/Spend/PushLimitAgreement.lean)
checks rejection on the same selected input for an empty scriptSig
and exactly 1,001 complete nonempty locking pushes within 10,000
bytes. With an unexpected witness, btcd rejects in NewEngine.
Otherwise Execute reports its depth error. Core returns false
after releasing all 1,001 payloads, with status seven when requested.
Replay with `lake build BtcLean.Impl.ISA.Spend.PushLimitAgreement`.

[Spend.agree_pushSequence](../../BtcLean/Impl/ISA/Spend/SequenceAgreement.lean)
uses the same ordered coins, input, flags and transaction for all
four runs. The scriptSig is empty. The locking script has one to
1,000 direct or length-prefixed pushes, each supplying 1 to 520
bytes, with a 10,000-byte limit on the encoded script. Negative zero
is false. With witness verification enabled, a nonempty witness
also causes rejection. The clients can report different errors.

The theorem assumes the documented ABI layouts, mapped images,
entry conditions and runtime contracts. In particular, the Core
proofs must keep the reader, all live payloads and the full header
allocation separate. Constructing those entries for every spend
remains open. Replay with `lake build BtcLean.Impl.ISA.Spend.SequenceAgreement`.

[Spend.agree_pair](../../BtcLean/Impl/ISA/Spend/PairAgreement.lean)
checks the same selected input on all four pins. The unlocking script
is empty. Each locking push supplies 1 to 520 bytes and may use a
different encoding. For example, `01 00 4c 01 01` passes the truth
test, while `01 01 02 00 80` leaves negative zero on top and fails.

The proof instantiates both btcd loops at depth two and checks that
Core uses the second item after moving the first header. A nonempty
unexpected witness always rejects. Core tests stack truth first, so
its optional status can differ even though all verdicts agree.
The theorem requires the machine entries, flag settings and runtime
responses described below for this script shape. It leaves general
entry coverage open. Replay with `lake build BtcLean.Impl.ISA.Spend.PairAgreement`.

[Spend.agree_payload](../../BtcLean/Impl/ISA/Spend/PayloadAgreement.lean)
proves agreement for an empty scriptSig and one locking push of one
to 520 bytes. The script may encode the length directly or use
PUSHDATA1, PUSHDATA2 or PUSHDATA4. All four runs accept exactly
when the item casts to true and the selected input has no unexpected
witness. For example, `02 00 80` is negative zero and rejects, while
`02 80 00` is true and passes the truth test.

When witness checks apply, the machine entries require P2SH and
use the selected witness. Both btcd binaries check its length at
construction. A nonempty witness causes error 63 without Execute.
Core checks the item first and reports status 2 for false data
or 42 for true data with an unexpected witness. With WITNESS off,
the btcd P2SH bit is immaterial because this script cannot be a
hash template. Each target retains its machine flag, memory and
runtime premises. These include disabled MINIMALDATA, SIGPUSHONLY
and CLEANSTACK. General entry coverage remains open.
Replay with `lake build BtcLean.Impl.ISA.Spend.PayloadAgreement`.

[Spend.agree_numberSuffix](../../BtcLean/Impl/ISA/Spend/NumberSuffixAgreement.lean)
proves four-way acceptance for an empty scriptSig and a locking
script containing OP_1 through OP_16 followed by zero through 201
OP_NOPs. All four checked runs share the transaction, ordered coins,
index, flags, opcode and count. Each has separate machine and runtime
conditions. Both btcd entries disable witness verification, so the
joint theorem requires witness checking off in the specification or
an empty selected witness. Both Core proofs additionally cover the
unexpected witness return. This theorem assumes each entry. It does
not construct memory and permissions for every such spend.
Replay with `lake build BtcLean.Impl.ISA.Spend.NumberSuffixAgreement`.

[ZeroOverLimitAgreement](../../BtcLean/Impl/ISA/Spend/ZeroOverLimitAgreement.lean)
and [NumberOverLimitAgreement](../../BtcLean/Impl/ISA/Spend/NumberOverLimitAgreement.lean)
prove rejection for all 17 initial constants followed by exactly
202 OP_NOPs. The selected input has an empty scriptSig. Both Go
constructors succeed and Execute returns error 15. Both Core
verifiers return false and report six when requested. The audit
requires each agreement to use all four linked theorems and the
independent verdict directly. Entry conditions remain explicit.
In particular the positive x86-64 Core proof reuses the witness and
template resources from the shorter case even though the count
error occurs first.
Replay with `lake build BtcLean.Impl.ISA.Spend.NumberOverLimitAgreement`.

[Spend.agree_numberSuffixUnexpected](../../BtcLean/Impl/ISA/Spend/NumberSuffixUnexpected.lean)
uses the same positive constants with zero through 201 OP_NOPs.
All four clients enable WITNESS and P2SH. Both btcd entries read
the length of the selected input witness. Both Core entries test
its emptiness. If the witness is nonempty, both Go constructors
return error 63 and the caller skips Execute. Both Core verifiers
return false. The independent verdict agrees for any witness
contents. This result assumes the four entries, including the
respective runtime contracts. The proofs only need the witness
fields that these branches read.
Replay with `lake build BtcLean.Impl.ISA.Spend.NumberSuffixUnexpected`.

[Spend.agree_numberSuffixAbsent](../../BtcLean/Impl/ISA/Spend/NumberSuffixAbsent.lean)
holds with both flags enabled and an empty selected witness.
The [RV64](../../BtcLean/Impl/ISA/RV64/ExecuteNumberSuffixAbsent.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/ExecuteNumberSuffixAbsent.lean)
proofs pass the returned engine to Execute and follow the positive
constant through all the OP_NOPs. The final Boolean check accepts.
The path audit requires both linked witness checks and excludes
the earlier proof with WITNESS off. The four entry and runtime
conditions remain hypotheses.
Replay with `lake build BtcLean.Impl.ISA.Spend.NumberSuffixAbsent`.

For OP_1 through OP_16 the selected input again has an empty
scriptSig. The specification accepts if witness checking is off
or the witness is empty. Under this condition the two Go Execute
calls return nil and both Core VerifyScript calls return true
with status zero when requested. The theorem retains the four
executions and their runtime and frame requirements. The Go paths
require the machine WITNESS bit off. Core relates its WITNESS and
P2SH bits to the specification. When witness checking applies,
the Core entries relate the two vector cursors to witness emptiness.
This path never reads individual witness elements.
This proves agreement on the result
under the individual entry conditions. A common encoding of all
consensus flags and coverage of arbitrary spends remain open.
Replay with `lake build BtcLean.Impl.ISA.Spend.PositiveAgreement`.

[PositiveExample.agree](../../BtcLean/Impl/ISA/Spend/PositiveWitness.lean)
supplies all four entries to that theorem. Input zero of the
[three-input transaction](../../BtcLean/Impl/ISA/Spend/PositiveExample.lean)
has an empty scriptSig and spends an OP_1 output. It has no witness
and all flags are off. Lean checks four runs returning the same true
verdict. This instance has no hypotheses. Each runtime response
comes from a concrete model. The proof binds the fields each client
observes on this path. It does not cover another script, establish a
general transaction encoding or verify the runtime implementations.
Replay with `lake build BtcLean.Impl.ISA.Spend.PositiveWitness`.
The axiom and path audits also check this theorem.

Core RV64 also [rejects an operation-count violation](#rv64-verifier-operation-limit)
from VerifyScript entry, with an empty unlocking script and 201 OP_NOPs
followed by another counted opcode in the locking script.

## Reproduce the inputs

Run these commands at the repository root. `btcd` is a local checkout of
[Roasbeef/btcd](https://github.com/Roasbeef/btcd) containing the pinned commit.
The cache needs about 2 GB for Core archives and extracted files alone.

```sh
export GOWORK=off GOTOOLCHAIN=go1.26.11
cache="$PWD/.lake/isa"
btcd=/path/to/btcd
go -C Verification/Btcd/RiscV run ./replay
go -C Verification/Btcd/RiscV run ./negative "$PWD/.lake/btcd-riscv64/btcd"
bash Verification/ISA/prepare.sh "$btcd" "$cache"
go -C Verification/ISA test ./...
go -C Verification/ISA vet ./...
go -C Verification/ISA run . "$cache"
lake build Tests.AxiomAudit
lake env lean Verification/ISA/PathAudit.lean
lake env lean --run Verification/ISA/SpendCheck.lean "$cache"
lake env lean --run Verification/ISA/EngineCheck.lean "$cache"
lake env lean --run Verification/ISA/CoreSpendCheck.lean
lake env lean Verification/ISA/CoreCheck.lean
lake env lean Verification/ISA/BarrierCheck.lean
python3 -B Verification/ISA/negative.py "$cache"
```

The starting point is btclean `57cb0a04efc5fef8009c9475c7d014dc83367f96`.
The release replay rebuilds btcd v0.26.0 on Linux/riscv64 with Go 1.26.11.
Its ELF SHA-256 is
`58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`.
All ten original negative controls must still pass. The tactic spelling in the
negative harness tracks the proof source, including Lean's renamed `ite` lemmas.

| Client | Target | SHA-256 of executable | Finality address | Bytes |
| --- | --- | --- | --- | ---: |
| btcd | RV64 | `1c4c29ffc5f73743f84de63d5789e5e887841281b79313b144bd9cd0849a92c7` | `0x2f9398` | 162 |
| btcd | x86-64 | `4de8b93a7eb92aa83896322cd5ce81a9f7d2d91e32734f4266d5f0e8cbebecd7` | `0x7c8b80` | 130 |
| Core | RV64 | `29c882cb550c35c8a4844450e09f6d39a4c05a7644c40946bac517ad4b26d464` | `0x32e7e6` | 114 |
| Core | x86-64 | `5d71700bdb7287a9f1cf524c5841be70f76d184648dc19d9c19cf3f2d71130d5` | `0x46d9d0` | 124 |

[prepare.sh](prepare.sh) archives
[btcd 45552f56](https://github.com/Roasbeef/btcd/tree/45552f566e31c0a23cc67e4b0cd6bf9a9d1f9ad4)
directly from Git. Both Linux builds use Go 1.26.12, no cgo, `-mod=readonly`,
`-trimpath` and `-buildvcs=false`. The ISA levels are `rva20u64` and `v1`.
The module replacements matter. In particular `txscript/v2` resolves to
`./txscript`, and the fork pins secp256k1 at `0331d2c0bbe5`. Check the
result with `go version -m "$cache/btcd-riscv64"` and the same command on
`btcd-amd64`.

Core is [v28.0](https://github.com/bitcoin/bitcoin/tree/110183746150428e6385880c79f8c5733b1361ba).
We used the published [Linux releases](https://bitcoincore.org/bin/bitcoin-core-28.0/)
and debug archives. [core.SHA256SUMS](core.SHA256SUMS) agrees with the Guix
build manifests from [achow101](https://github.com/bitcoin-core/guix.sigs/blob/main/28.0/achow101/noncodesigned.SHA256SUMS),
[fanquake](https://github.com/bitcoin-core/guix.sigs/blob/main/28.0/fanquake/noncodesigned.SHA256SUMS)
and [guggero](https://github.com/bitcoin-core/guix.sigs/blob/main/28.0/guggero/noncodesigned.SHA256SUMS).
A local Guix rebuild remains unverified. To reproduce it on a configured Linux
host, run the [v28.0 build](https://github.com/bitcoin/bitcoin/blob/v28.0/contrib/guix/README.md)
at the pinned revision with
`HOSTS='riscv64-linux-gnu x86_64-linux-gnu' ./contrib/guix/guix-build` and
compare the resulting archives with those checksums.

[segments.tsv](segments.tsv) records every PT_LOAD file range, permission
mask, digest and zero-filled tail. [symbols.tsv](symbols.tsv) binds 843
code and data ranges, including the RV64 memcpy stub used for signature
growth and the x86-64 cold sections of Core's two interpreters.
Four further Lean files hold addresses and bytes that no generator
writes, for example Core's exception tables. [written.go](written.go)
lists them and compares each definition with the pinned binary.
To regenerate both files and the Lean byte arrays after checking
the pins, use `go -C Verification/ISA run . -write "$cache"`. Normal replay
compares files and never rewrites them.

[SpendImages](../../BtcLean/Impl/ISA/SpendImages.lean) includes both
btcd constructors, the exported Execute methods and the internal
execution loops. It includes the parsing, dispatch and stack helpers,
the two stack-growth functions and the RV64 linker trampolines. For
Core it includes both VerifyScript bodies and the separate x86-64
cold section. Both Core targets include the 16-byte `memcmp@plt` stub and
the address of its dynamic jump slot. These identify the call boundary,
leaving the resolved library function to the loader. Function arrays
come from executable segments.
The first checked constructor return is described below.

[SavedStackImages](../../BtcLean/Impl/ISA/SavedStackImages.lean) records
`getStack` and `setStack` on both btcd targets, `runtime.growslice` and its
RV64 trampoline. `Step` saves the stack of a P2SH unlocking script with
the first function and restores it with the second.

[MultisigImages](../../BtcLean/Impl/ISA/MultisigImages.lean) binds
`opcodeCheckMultiSig` on both btcd targets with `(*stack).PopInt` and
`MakeScriptNum`, which read the two counts. The opcode allocates one
`parsedSigInfo` per signature. The generator checks the descriptors of
that record and of its pointer. `runtime.gcWriteBarrier1` has a linker
trampoline on RV64. The module also binds `opcodeCheckSigVerify` and
`opcodeCheckMultiSigVerify`, which call the check and then
`abstractVerify`. Core runs these opcodes inside EvalScript and needs no
new image. Replay with `lake build BtcLean.Impl.ISA.MultisigImages`.

[StackOpcodeImages](../../BtcLean/Impl/ISA/StackOpcodeImages.lean) binds
the stack methods `OverN`, `RotN`, `SwapN`, `RollN` and `Tuck` and the
opcode functions for TOALTSTACK, FROMALTSTACK, IFDUP, PICK, ROLL and SIZE
on both btcd targets. `nipN` moves the items above the removed one with
`runtime.typedslicecopy`, which has a linker trampoline on RV64. Replay
with `lake build BtcLean.Impl.ISA.StackOpcodeImages`.

[ConditionalImages](../../BtcLean/Impl/ISA/ConditionalImages.lean) binds
`opcodeIf`, `opcodeNotIf` and `popIfBool` on both btcd targets. The code of
OP_ELSE and OP_ENDIF is in `dispatchOpcode`. On RV64 it reaches
`runtime.concatstring4` through the first of two linker trampolines. The open
conditionals are a slice of `int`, and the generator checks its descriptor.
Replay with `lake build BtcLean.Impl.ISA.ConditionalImages`.

[ProgramImages](../../BtcLean/Impl/ISA/ProgramImages.lean) binds
`(*Engine).verifyWitnessProgram` on both btcd targets. For a 20-byte
program the function calls `payToPubKeyHashScript`, which builds the
script in a stack buffer with `runtime.growsliceBuf` and moves it to the
heap with `runtime.moveSliceNoScan`. The module also binds
`fetchInputPrevOut`, the lookup of the spent output in the constructor.
Replay with `lake build BtcLean.Impl.ISA.ProgramImages`.

[SigAddImages](../../BtcLean/Impl/ISA/SigAddImages.lean) records
`opcodeCheckSigAdd` on both btcd targets.

[StackImages](../../BtcLean/Impl/ISA/StackImages.lean) records the
linked `(*stack).DupN` bodies on both btcd targets. The RV64 body
occupies 430 bytes at 0x2d5cd8 and the x86-64 body occupies 532
bytes at 0x79c420. The inventory checks both against the existing
executable segments. The same module contains both OP_HASH160
handlers, their `[20]byte` type descriptors, the linked Hash160
and RIPEMD-160 wrappers, SHA-256 and its RV64 trampoline. On both
pins it includes the `Write` and `Sum` methods of Go's RIPEMD-160
digest. These entries identify the linked methods and their bytes.
They make no claim about the computed digest. Both pins include
`opcodeEqualVerify`, `opcodeEqual`, `abstractVerify`, `opcodeCheckSig` and the
`runtime.memequal` and `runtime.concatstring2` entries. They also supply
the two failure strings and the `[1]byte` allocation type. RV64 pins the
linker trampolines and x86-64 pins `memeqbody` and the `executeOpcode`
switch table.

[SignatureImages](../../BtcLean/Impl/ISA/SignatureImages.lean) records
`newBaseSigVerifier`, `parseBaseSigVerifier` and `parseBaseSigAndPubkey`
on both targets. It also binds the engine's public key and signature
encoding checks, the `scriptcrypto` ECDSA key and signature parsing
helpers, and both `(*sigVerifier).Verify` and `(*baseSigVerifier).Verify`.
The generator also follows the two words of `errECDSAParse` to the
`*errors.errorString` interface table, string header and 44-byte literal.
The writable headers record their file contents before any Go runtime
writes. The linked `errors.As` code and its RV64 trampoline accompany the
`txscript.Error` and `*txscript.Error` descriptors. The concrete type word
in the interface table and the pointer's element word must both refer to
the same descriptor. A signature verdict requires additional execution proofs.

[LegacyImages](../../BtcLean/Impl/ISA/LegacyImages.lean) binds
`removeSignature`, `pushEncoding`, `findAndDelete`, `scriptOpEnd`,
`calcSignatureHash` and `checkSignature` in both btcd executables. It
also records both `runtime.memmove` entries and the RV64 trampoline.
The signing helpers include `removeOpcodeRaw`, `shallowCopyTx` and the
32-byte array descriptor for SINGLE without a corresponding output.
The generator checks its element against each executable's byte type.
For the transaction copy it checks that both pointer descriptors name
their own record type. Each pointer occupies eight bytes. An input
occupies 96 bytes and an output occupies 32. The corresponding pointer
prefixes span 72 and 16 bytes. The [Lean checks](../../BtcLean/Impl/ISA/TxTypeInfo.lean)
derive these fields from the mapped bytes. The caller must establish
those mappings before the corresponding allocation requests.
The existing `SpendImages` supplies the `runtime.makeslice` entries.
These bytes identify call targets. Execution proofs must still establish
which bytes the caller reads and the result of each call.

[SegwitImages](../../BtcLean/Impl/ISA/SegwitImages.lean) binds the
version-zero signing path in both btcd executables. It holds
`calcWitnessSignatureHashRaw`, its writer callback and the nested
callback that hashes one output under SINGLE. The midstate constructor
`newTxSigHashes`, its prevout, sequence and output hashes and
`verifySegwitV0` come from the same segments. The callback allocates
its scratch through `[4]byte` and `[8]byte`, whose descriptors must
name each executable's byte type. Core needs no new image for this
path. Its `SignatureHash` in
[CoreSignatureImages](../../BtcLean/Impl/ISA/CoreSignatureImages.lean)
serves both the legacy and the version-zero digest.
Replay with `lake build BtcLean.Impl.ISA.SegwitImages`.

[WireImages](../../BtcLean/Impl/ISA/WireImages.lean) binds the deferred
functions of `WriteVarBytes`, `WriteTxOut` and `WriteOutPoint` in both btcd
executables. Each one offers the eight-byte buffer of its writer to the
channel `binarySerializer`. The first two writers are in `SegwitImages`,
`WriteOutPoint` is in `TaprootImages`, and the functions that they call are in
`LegacySerializerImages`. Core needs no new image.
Replay with `lake build BtcLean.Impl.ISA.WireImages`.

`WriteVarBytes` and `WriteTxOut` are proved from entry to return, in
[RV64/WireLinked](../../BtcLean/Impl/ISA/RV64/WireLinked.lean) and
[X86/WireLinked](../../BtcLean/Impl/ISA/X86/WireLinked.lean). They get
their buffer from the pool or from the allocator, append the serialization
of their argument to the SHA-256 digest and give the buffer back. The
BIP143 hash and the BIP341 hash for SINGLE take these facts through
`WireRuns`. A caller still assumes contracts for the Go runtime and for the
SHA-256 digest. `SegwitHash.Tools.linked` puts the linked writers into the
BIP143 hash.

The BIP341 hash collects its message in a `bytes.Buffer`.
[RV64/BufferLinked](../../BtcLean/Impl/ISA/RV64/BufferLinked.lean) and
[X86/BufferLinked](../../BtcLean/Impl/ISA/X86/BufferLinked.lean) prove the same
two writers, `WriteOutPoint` and `binary.Write` for this buffer. The Taproot
theorems take these facts through `BufferRuns`. The buffer may lie in the heap or
in the frame of the caller.

[AmountImages](../../BtcLean/Impl/ISA/AmountImages.lean) binds what
`binary.Write` needs for an `int64`: the type descriptor, the method `PutUint64`
of the little-endian order and, on x86-64, two entries in the jump tables of
`encoding/binary`. `calcHashInputAmounts` writes each amount this way.
`AmountRuns` states the fact, and the two BufferLinked modules prove it. Core
needs no new image.
Replay with `lake build BtcLean.Impl.ISA.AmountImages`.

[SigHashesImages](../../BtcLean/Impl/ISA/SigHashesImages.lean) binds the type
descriptor of `TxSigHashes`. `newTxSigHashes` asks the allocator for an object of
this type if the caller of NewEngine passes no cached hashes. Core needs no new
image. Replay with `lake build BtcLean.Impl.ISA.SigHashesImages`.

[GrowImages](../../BtcLean/Impl/ISA/GrowImages.lean) binds the code that makes a
`bytes.Buffer` larger: `grow`, `growSlice` and the function that it defers. It
also binds two runtime functions that they call, `memclrNoHeapPointers` and
`gorecover`. Core needs no new image.
Replay with `lake build BtcLean.Impl.ISA.GrowImages`.

[RV64/WriteLinked](../../BtcLean/Impl/ISA/RV64/WriteLinked.lean) and
[X86/WriteLinked](../../BtcLean/Impl/ISA/X86/WriteLinked.lean) prove the methods
`Write` and `WriteByte` of the buffer from entry to return, together with the
growth of the slice. The writers above and the Taproot theorems take
this fact through `WriteRuns`. `makeslice`, `growslice`, `memmove`,
`memclrNoHeapPointers` and `gorecover` are contracts. The contract for
`growslice` covers an append to a nil slice, and the new array has at most
`2 * n + 8192` bytes for a request of `n` bytes. The proof assumes that the
write barrier is off and that no allocation panics.

[FinalDataImages](../../BtcLean/Impl/ISA/FinalDataImages.lean) binds
`finalOpcodeData`, which returns the redeem script of a P2SH input to
`buildWitnessProgram`. It calls only `ScriptTokenizer.Next`,
`runtime.morestack_noctxt` and, for a script version other than zero,
`runtime.convT`. `canonicalDataPushScript` returns the canonical push of the
redeem script. For 2 to 75 bytes it calls only `runtime.newobject`,
`runtime.growslice`, `runtime.memmove` and `runtime.morestack_noctxt`. For
other lengths it calls `ScriptBuilder`, which has no image. Core needs no new
image.
Replay with `lake build BtcLean.Impl.ISA.FinalDataImages`.

[TaprootImages](../../BtcLean/Impl/ISA/TaprootImages.lean) binds
`calcTaprootSignatureHashRaw`, its digest extensions, the key and script path
verifiers, the leaf commitment check and the functions at the Schnorr boundary
in both btcd executables. It also binds the buffer methods, HashB, type
descriptors, tag and static errors that the BIP341 sighash uses. On x86-64 it
binds the two entries for an `int32` in the jump tables of `encoding/binary`.
For the script path it binds the parser of the control block, the byte and
interface comparisons, the tags of the three tree hashes and the two static
errors of the key tweak. These bytes identify call targets. They make no claim
about a digest or a signature verdict.
Replay with `lake build BtcLean.Impl.ISA.TaprootImages`.

[TagImages](../../BtcLean/Impl/ISA/TagImages.lean) binds the callees of
`chainhash.TaggedHash` that no other proof uses: the runtime lookup
`mapaccess2_faststr` and `Hash.SetBytes`. It also binds the descriptor of the
map type and records the addresses of `precomputedTags` and of the zero value
of the runtime. Core needs no new image.
Replay with `lake build BtcLean.Impl.ISA.TagImages`.

[RV64/TagHashRuns](../../BtcLean/Impl/ISA/RV64/TagHashRuns.lean) and
[X86/TagHashRuns](../../BtcLean/Impl/ISA/X86/TagHashRuns.lean) prove
`TaggedHash` from entry to return. The Taproot theorems take this fact through
`TagRuns`. Package initialization fills `precomputedTags`, and that code is
outside the proof. So the caller assumes that each value in the map is the
SHA-256 digest of its key. The lookup itself, the SHA-256 digest and the
allocator are contracts.

[RV64/HashBRun](../../BtcLean/Impl/ISA/RV64/HashBRun.lean) and
[X86/HashBRun](../../BtcLean/Impl/ISA/X86/HashBRun.lean) do the same for
`chainhash.HashB`, which hashes the serialized annex. The Taproot theorems take
the fact through `HashBRuns`. The allocator and `sha256.Sum256` are contracts.

[X86/ModelTaprootTools](../../BtcLean/Impl/ISA/X86/ModelTaprootTools.lean) shows
that one example memory meets the premises about the signature check. On RV64,
[RV64/ModelLinked](../../BtcLean/Impl/ISA/RV64/ModelLinked.lean) and
[RV64/SpendLinked](../../BtcLean/Impl/ISA/RV64/SpendLinked.lean) do so for the
two example memories. There the linked code of the wire writers, of
`bytes.Buffer`, of `TaggedHash` and of `HashB` runs. The library of the example
has no reply for these functions.

[RV64/InterfaceEqual](../../BtcLean/Impl/ISA/RV64/InterfaceEqual.lean) and
[X86/InterfaceEqual](../../BtcLean/Impl/ISA/X86/InterfaceEqual.lean) prove
`runtime.ifaceeq` for an error from `errors.New`. The commitment check uses it
to recognize two errors of the key tweak. The function reads the type descriptor
and compares two pointers, and it calls no other function.

[CoreTaprootImages](../../BtcLean/Impl/ISA/CoreTaprootImages.lean) binds
`SignatureHashSchnorr`, `CheckSchnorrSignature`, `VerifySchnorrSignature`,
the `XOnlyPubKey` methods and the leaf, branch and root hashes in both
Core executables. It also binds the three libsecp256k1 entry points that
these functions call. The four tagged hashers live in BSS, so the module
records only their addresses. A proof must assume or derive the state
that the static constructors leave there.
Replay with `lake build BtcLean.Impl.ISA.CoreTaprootImages`.

[SignatureCacheImages](../../BtcLean/Impl/ISA/SignatureCacheImages.lean) binds
the class `CachingTransactionSignatureChecker`, which bitcoind uses to validate
blocks, in both Core executables. It holds the two methods that verify a
signature, the two functions that hash an entry of the cache,
`SignatureCache::Get`, `SignatureCache::Set` and the method table with its
relocations. It also holds `insert` and `epoch_check` of the cuckoo table. The
calls to the lock functions of the C library go through the global offset table
on RV64 and through PLT stubs on x86-64. RV64 also has the PLT stubs of the two
atomic operations of libatomic. The proofs run all these functions of Core. The
lock functions and the operations of libatomic are contracts.
Replay with `lake build BtcLean.Impl.ISA.SignatureCacheImages`.

[SigCacheCallImages](../../BtcLean/Impl/ISA/SigCacheCallImages.lean) binds what
btcd's own signature cache calls in both btcd executables: the deferred function
of `Add`, the lock `sync.RWMutex`, the Go map functions and the write barrier for
an entry. The methods of the cache are in
[SigCacheImages](../../BtcLean/Impl/ISA/SigCacheImages.lean). Core needs no new
image. Replay with `lake build BtcLean.Impl.ISA.SigCacheCallImages`.

[RV64/SigCacheMeets](../../BtcLean/Impl/ISA/RV64/SigCacheMeets.lean) proves
`Exists` and `Add` on RV64 from entry to return, with the comparison of the bytes
and the deferred release of the lock. So an engine may hold a cache from
`NewSigCache`, and its verdict stays the same. Other goroutines share the lock and
the map. `CacheTools` states the contracts for them, and `Atomic` treats the
atomic addition to the counter of the readers like a call. The lookup may promise
that a found entry passes its check, because `Add` gives the map only such
entries. [RV64/ModelKeeper](../../BtcLean/Impl/ISA/RV64/ModelKeeper.lean) puts
such a cache into the memory of the complete example, where one library meets
these contracts together with all others. So `every_spend` in
[RV64/ModelVerdict](../../BtcLean/Impl/ISA/RV64/ModelVerdict.lean) holds for a
caller that passes this cache and for a caller that passes nil.

[LegacyCheckImages](../../BtcLean/Impl/ISA/LegacyCheckImages.lean)
binds `verifySigCheck` and `scriptcrypto.ECDSAVerify` in both btcd
executables. A caller proof must still show that the arguments at the
crypto boundary contain the public key, signature and computed digest.

[BinaryWriterImages](../../BtcLean/Impl/ISA/BinaryWriterImages.lean)
binds the size check, fast encoder and little-endian uint32 method
used to write the signing type. Both loaded method tables point to
the matching helper at byte offset 32. The slot proof reads those
eight bytes separately from the helper's execute permission.
On x86-64 the descriptor supplies the type hash `0x16d806e3`.
Bits 19 through 25 select slot 91. The loaded entries in the
size and fast encoding tables point to offsets 588 and 1145
inside their respective linked functions.
Replay with `lake build BtcLean.Impl.ISA.BinaryWriterImages`.

[LegacySerializerImages](../../BtcLean/Impl/ISA/LegacySerializerImages.lean)
binds the callback that writes the modified transaction for
`DoubleHashRaw` and the driver that invokes it. Each target also
provides the wire encoder, its deferred buffer return and the writers
for outpoints, inputs, outputs, CompactSize counts and byte strings.
The RV64 image includes the linker trampolines for `DoubleHashRaw` and
`BtcEncode`. Proving which bytes reach the digest requires execution
of the callback and the writers.

The encoder borrows and returns its scratch buffer through Go's
nonblocking channel operations. Both entry points and the RV64
trampolines are pinned. The serializer slot starts as eight zero
bytes in the ELF image. An initialized channel at that address
requires a separate runtime condition. The callback writes the
hash type through `encoding/binary.Write` with the linked little-endian
table and a four-byte, pointer-free `uint32` type descriptor.

The hash driver also brings in the SHA-256 digest and pointer
descriptors, the `hash.Hash` method table and the assertion to
`io.Writer`. The extractor checks the digest pointer, the Reset, Sum
and Write methods, and the target interface against a second linked
`io.Writer` table. It checks the initial cache pointer against the
24-byte zero-filled cache. That initial value need not survive a Go
runtime update. A proof using it must establish the live cache state.

The [digest layout](../../BtcLean/Impl/ISA/ShaTypeInfo.lean) uses
the linked 120-byte record without pointers. On both ISAs the
[writer assertion](../../BtcLean/Impl/ISA/WriterInfo.lean) names the
same interface as the separate writer table for bytes.Buffer.
The digest's hash table gives the linked Reset, Sum and Write entries.
The [dynamic table](../../BtcLean/Impl/ISA/WriterTable.lean) models
the four words a successful runtime lookup can supply. Its memory
proof recovers both type pointers, a zero word and the Write address.
The caller must establish the cache contents and reach the lookup.
Replay with `lake build BtcLean.Impl.ISA.ShaTypeInfo BtcLean.Impl.ISA.WriterInfo BtcLean.Impl.ISA.WriterTable`.

[ShaStream.At.sum_read](../../BtcLean/Impl/ISA/ShaStreamSum.lean)
connects the modeled Sum operation on a recorded SHA stream to the
second hash's measured input. With an empty prefix it writes exactly
32 bytes. The caller supplies the actual guard, arguments, fresh
destination and read and write permissions.

The [streaming SHA model](../../BtcLean/Impl/ISA/ShaStreamWrite.lean)
reads the incoming slice, eight chaining words, pending prefix and total
byte count. The 120-byte Go receiver uses little-endian words and a zero
SHA-224 selector. Only occupied buffer bytes affect the result. With the
total byte count below 2^64, finalization agrees with hashing the full
concatenation through [Lean SHA-256](../../BtcLean/Crypto/Sha256Stream.lean).
The model preserves unused buffer bytes. Callers supply measured entry,
permissions, ABI and frame conditions. The linked SHA implementation
remains outside this primitive model.

Replay with `lake build BtcLean.Impl.ISA.ShaStreamWrite`.

The [digest-state check](../../BtcLean/Impl/ISA/HashInitial.lean)
unpacks four little-endian words into the eight initial SHA-256
values used by the Lean hash. The other 88 bytes must be zero.
This identifies an initial state. It leaves compression and the
message bytes to separate proofs.
Replay with `lake build BtcLean.Impl.ISA.HashInitial`.

The [CompactSize writer fields](../../BtcLean/Impl/ISA/SerializerCompact.lean)
match the independent codec for every count below 2^32. For counts
starting at 253 and 65536 the corresponding marker and the two-
or four-byte little-endian payload are separate memory premises.
Callers must still establish the selected width and stores.

Replay with `lake build BtcLean.Impl.ISA.SerializerCompact`.

The [four-byte readback](../../BtcLean/Impl/ISA/SerializerWord.lean)
identifies a measured 32-bit field with the exact bytes at the
writer's pointer in address order. It uses the independent
little-endian codec and assumes no alignment.

Replay with `lake build BtcLean.Impl.ISA.SerializerWord`.

The [serializer channel](../../BtcLean/Impl/ISA/SerializerChannel.lean)
models one open buffered channel with no concurrent activity, empty
at the first nonblocking receive. The scratch slice has length and
capacity eight when returned. The initialized pointer differs from
the zero BSS value. Runtime initialization, channel internals and
the machine caller are separate obligations.
Replay with `lake build BtcLean.Impl.ISA.SerializerChannel`.

[CoreCompactImages](../../BtcLean/Impl/ISA/CoreCompactImages.lean)
binds the CompactSize writer specialized for `HashWriter`. The two
pinned functions start at 0x11d2da on RV64 (214 bytes) and 0x20d890
on x86-64 (277 bytes). Each linked caller must reach that entry and
supply the receiver and count.
Replay with `lake build BtcLean.Impl.ISA.CoreCompactImages`.

[CoreWriterImages](../../BtcLean/Impl/ISA/CoreWriterImages.lean)
binds the two linked output serializers and the SHA-256 reset
routines. The RV64 entries are 0x64eab2 (130 bytes) and 0x66ee4e
(126 bytes). Their x86-64 counterparts are 0x831440 (138 bytes)
and 0x84bc50 (84 bytes). The serializers take an amount and the
address of its locking script. Replay the bindings with
`lake build BtcLean.Impl.ISA.CoreWriterImages`.

[CoreSignatureImages](../../BtcLean/Impl/ISA/CoreSignatureImages.lean)
binds the linked EvalChecksig helpers at 0x648b40 on RV64 (772 bytes)
and 0x828f10 on x86-64 (1,029 bytes). The same pins cover the CScript
push operator, FindAndDelete, both encoding checks, the 248-byte
IsValidSignatureEncoding helper at 0x6477a6 and 0x8276c0, and
`GenericTransactionSignatureChecker<CTransaction>::CheckECDSASignature`.
The 80-byte virtual table records the unrelocated bytes. The generator
checks the nine relative relocation addends against the dynamic tables.
The first method slot at offset 16 targets 0x651a6a on RV64 and 0x834570
on x86-64, plus the load bias. Establishing a live receiver and the
loader's writes remains a caller obligation.

The virtual slot 48 bytes after the first method names
`VerifyECDSASignature` for the same transaction class, at 0x64ed34 on
RV64 and 0x831710 on x86-64. Both pins include the matching
`SignatureHash<CTransaction>`, `CPubKey::Verify`, the lax DER parser
and the secp256k1 public key parser, compact signature parser, signature
normalization and verification functions. The lax DER parser calls the
compact parser on a zeroed input before checking the signature length.
The generator checks that the static context pointer has one relative
relocation to the 208-byte object. The inventory hashes the original
file bytes. The loaded context applies the two relative relocations
at offsets 168 and 184 with zero load bias. They must name the default
illegal-argument and error callbacks respectively. No other relocation
can overlap this object. These bindings establish the targets. They
supply no signing digest, parser result or signature verdict.

The push operator calls local copies of `prevector::insert` at 0x3b96ac
on RV64 and 0x517d80 on x86-64. The generator binds those copies,
`prevector::change_capacity` and the imported `malloc` and `free`
stubs. The x86-64 `malloc` import uses an eight-byte `.plt.got` entry.
Its RIP-relative jump reads the unique `GLOB_DAT` slot for
`malloc@GLIBC_2.2.5`. Both RV64 stubs and x86-64 `free` use ordinary
PLT jump slots. Loader resolution and allocation results remain explicit
caller obligations.

[CoreStackImages](../../BtcLean/Impl/ISA/CoreStackImages.lean) binds
the `popstack` helper in both Core executables. The debug symbols for
`vchTrue` and `vchFalse` identify two 24-byte objects wholly inside
the writable zero-fill region on each target. Their linked addresses
require the loader bias. The caller must establish the initialized
contents before reading a Boolean vector.

[CoreHashImages](../../BtcLean/Impl/ISA/CoreHashImages.lean) binds
the SHA-256 and RIPEMD-160 constructors, `Write` and `Finalize`.
Each constructor has two names at the same address. We select
the complete-object constructor (`C1`) once. Each of the twelve
function entries identifies bytes from the original Core executable.
Two additional read-only ranges supply the eight SHA-256 initial
words and the first four RIPEMD-160 words on x86-64. Its fifth
RIPEMD-160 word is an immediate. RV64 embeds all the words.
The extraction alone makes no claim about their return values.

The same image binds the 32 bytes of `uint256::ONE` in both Core
executables. RV64 obtains its address from a GOT entry. The extractor
checks that a single relative relocation at that word names the
constant. For the input and output counts, the RV64 hash routine loads
the inverses of 13 and 5 modulo 2^64. It first shifts the byte distances
by three to account for the factor of eight in both record widths.

The RV64 public key verifier reads a second GOT entry at 0xd071f8.
Its relative relocation points to the static context slot at 0xd004a0.
That slot in turn points to the context at 0xce7230. The extractor
checks each relocation against its own ELF object and rejects any
overlapping relocation. x86-64 addresses its context slot directly.

[WitnessImages](../../BtcLean/Impl/ISA/WitnessImages.lean) records
the bytes for `(*Engine).buildWitnessProgram`, `IsWitnessProgram`
and `ExtractWitnessProgramInfo` on both pinned btcd targets.
The constructor helper starts at 0x2c8500 on RV64 and 0x78c080 on
x86-64. The inventory checks each symbol against its executable
load segment. A symbol alone does not establish which calls the
compiler inlined or what the helper returns.

[WitnessFields](../../BtcLean/Impl/ISA/Spend/WitnessFields.lean)
extends the same selected entry with the witness length at input
offset 72. Both constructors reload the transaction size and pointer
array after allocating the stacks. They test only the selected length
to decide whether a witness is present. The four fields must be live
outside the constructor frame across those allocations.

[PushOnlyImages](../../BtcLean/Impl/ISA/PushOnlyImages.lean) binds
both copies of `IsPushOnlyScript`. The RV64 function has 162 bytes
at 0x2d0e10 and the x86-64 function has 169 bytes at 0x795ee0.
The [shared lemmas](../../BtcLean/Impl/ISA/Spend/PushOnly.lean)
show that a push-only script parses completely and that the opcode
test continues past the full operand. Replay the extraction with
`go -C Verification/ISA run . "$cache"` and the lemmas with
`lake build BtcLean.Impl.ISA.Spend.PushOnly`.

[CoreOpcodeImages](../../BtcLean/Impl/ISA/CoreOpcodeImages.lean) binds
the helpers that Core's multisig handler calls and the other opcodes on
the proved paths do not. `ReadNumber` is the `CScriptNum` constructor,
with 370 bytes at 0x5d5d3e on RV64 and 422 bytes at 0x6d5030 on x86-64.
`StackPush` copies a byte vector to the top of the stack, with 662 bytes
at 0x5e1818 and 781 bytes at 0x79ae60. The x86-64 compiler also keeps the
index check `StackRange` out of line, with 92 bytes at 0x827660. Replay
with `lake build BtcLean.Impl.ISA.CoreOpcodeImages`.

The x86-64 btcd dispatcher reads 256 absolute pointers from the read-only
range at `0xb155e0`. The binder names this range `OpcodeTargets` and
rejects writable or executable mappings. [Opcode](../../BtcLean/Impl/ISA/X86/Opcode.lean)
decodes all 853 instructions in the function and checks each pointer
against the resulting instruction starts. The proof of `jump` starts at
offset 47 with RBX pointing to the opcode byte. It checks both reads
and follows the machine's indirect branch to the pinned target.
OP_0 goes to offset 61 and OP_1 through OP_16 go to offset 463.
This establishes which handler runs. The effects of the handlers
need separate proofs. Replay with `lake build BtcLean.Impl.ISA.X86.Opcode`.

The Go allocation type pointers refer to unnamed read-only data.
The binder checks the first 24 bytes of each descriptor in both
executables, including size, pointer prefix, alignment and kind.
The engine occupies 440 bytes, the script pair 48 bytes, each stack
element 24 bytes and each serialized number byte one byte. Allocation
and the runtime's interpretation of these types remain contracts.

The checker trusts the Go ELF parser and hashing code. It checks the debug
file's own hash and Core's debug link and CRC. Only the executable supplies
instruction bytes. Each symbol must lie in one load segment with the right
permissions. The section and segment must yield the same file offset.
Lean checks the resulting arrays. The ELF-to-array binding is an external
replay step. No compiler correctness assumption connects two different builds.

### NewEngine with empty scriptSig and scriptPubKey

The [RV64](../../BtcLean/Impl/ISA/RV64/EngineResult.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EngineResult.lean) proofs of
`returns_empty` cover a valid index in a represented transaction whose
ordered spent coins match its input count. Both scripts are empty.
Witness data and flags are arbitrary. The constructor checks the index
and slice lengths, constructs error 10 and returns a nil engine. The
caller rejects without invoking Execute, which agrees with
[`scriptCheck_empty`](../../BtcLean/Impl/ISA/Spend/Empty.lean).

The initial guard must admit the frame. The caller supplies mapped
code, an error interface table, permissions and a separate 296-byte
stack area including spills. The checked prefix stops at the mapped
`runtime.convT` with a readable error and a type pointer matching the
linked interface table. RV64 also executes the linker trampoline.
The contract assumes successful allocation, the runtime interpretation
of that type, a copy outside the frame and a return to the saved link
with protected bytes and the specified registers intact. The checked
continuation retires the actual return. Neither stack growth nor
nonempty scripts are covered by this theorem.

[SpendCheck](SpendCheck.lean) tests all three positions in a three-input
slice on each binary. It checks the exact message bytes at the returned
pointer using a synthetic copy response. Its nine nonempty controls per
target stop at the next constructor test. They make no verdict claim.

### x86-64 btcd on nonempty scripts

[X86.NewEngine.selectInput](../../BtcLean/Impl/ISA/X86/NewEngine.lean)
checks the transaction index and scriptSig header for any represented
length. It preserves the caller's frame pointer, return address and
fetcher interface, and saves both scripts, the transaction, index,
flags, cache pointers and input amount. With either script nonempty,
`requestEngine` follows the direct call to `runtime.newobject`. The
return address names offset 261. `Request.size` proves RAX points to a
descriptor whose size field is 440. This proof ends at the request.
Replay with `lake build BtcLean.Impl.ISA.X86.NewEngine`.

[EngineClear](../../BtcLean/Impl/ISA/X86/EngineClear.lean) starts at
offset 261 with the engine pointer in RAX and XMM15 zero. The constructor
clears 64 bytes per iteration. After six iterations the last four vector
stores overlap by eight bytes and clear the remaining 56 bytes. The
proof accounts for every store, preserves all bytes outside the object
and reaches offset 315 with the engine pointer in RCX. The initial
contents of the allocation are arbitrary.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineClear`.

[EngineFields](../../BtcLean/Impl/ISA/X86/EngineFields.lean) checks
the load from the flag spill and the read of `runtime.writeBarrier`.
With the barrier disabled, the constructor stores the 32-bit flags
at offset zero, two cache pointers at offsets 88 and 96 and the
amount at offset 416. The exact memory result preserves every byte
outside the engine. The proof stops at offset 418 of NewEngine
before the first flag test.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineFields`.

[EnginePair](../../BtcLean/Impl/ISA/X86/EnginePair.lean) follows the
P2SH branches with CLEANSTACK and SIGPUSHONLY off and a locking script
length other than 23. Both paths reach the same request for a 48-byte
script pair. The caller saves the engine pointer at frame offset 184
and pushes the return address for NewEngine offset 824.

[EngineObject](../../BtcLean/Impl/ISA/X86/EngineObject.lean) requires
the mapped newobject code, a readable return word and a mapped type
descriptor. A successful response pops the link, preserves RBP, R14,
FS, XMM15 and the protected bytes, and supplies fresh aligned storage
with canonical read and write permissions. The argument spills and
saved caller words fit in the upper 224 bytes of the frame.
Replay with
`lake build BtcLean.Impl.ISA.X86.EnginePair BtcLean.Impl.ISA.X86.EngineObject`.

[EngineSetup](../../BtcLean/Impl/ISA/X86/EngineSetup.lean) composes
the two checked traces with one successful call to newobject. Under
the conditions above, `requestScripts` starts at the function entry
and reaches the second allocator entry with the initialized engine
and caller arguments intact. It also proves preservation of protected
reads outside the frame. No parser result or script verdict is assumed.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineSetup`.

[EngineHeaders](../../BtcLean/Impl/ISA/X86/EngineHeaders.lean) follows the
second allocator return through the disabled write barrier to the parsing
loop. It checks both data pointers, lengths and capacities and proves that
only the two headers and the local pointer slot change. The caller still
has to supply the scriptPubKey for the selected coin.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineHeaders`.

[EngineLoop](../../BtcLean/Impl/ISA/X86/EngineLoop.lean) connects both
typed allocations to the first loop test at NewEngine+1159. The second
call protects the full 440-byte engine in addition to the caller's live
bytes. Neither allocation assumes zeroed storage. At loop entry RAX points
to the two headers, RBX is zero and both local pointer slots are intact.
The path uses the same flag, stack and length restrictions as
`requestScripts`. Parsing starts after this point.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineLoop`.

[EngineParse](../../BtcLean/Impl/ISA/X86/EngineParse.lean) checks the
index and signed length tests for either header when the length is
at most 10,000 bytes. It proves the saved index, cursor and pushed link
to NewEngine+1212, then specializes the result to the selected input's
scriptSig header at index zero. Preserving the payload across allocation
requires the caller to include its bytes in the live set. The proof ends
at checkScriptParses entry.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineParse`.

[ParseEntry](../../BtcLean/Impl/ISA/X86/ParseEntry.lean) checks the
version-zero parser through its first call to ScriptTokenizer.Next.
Relative to the stack pointer at Next entry, the temporary tokenizer
starts at offset 24 and the receiver at 112 on both architectures.
RV64 passes the link in x1. On x86-64 CALL pushes the link onto the stack.
Six MOVUPS stores write eleven distinct words because the last store
repeats one word. The same overlap occurs in the copy. Both traces
produce the same tokenizer contents, so they share
`RV64.Parse.fresh_copied` to prove the initial cursor, ordinal, error
and slice fields. The x86-64 proof also checks the caller's return
address, saved frame pointer and new link to offset 328.
Replay with `lake build BtcLean.Impl.ISA.X86.ParseEntry`.

[NextAccess](../../BtcLean/Impl/ISA/X86/NextAccess.lean) checks the
tokenizer's guard and frame-pointer spill. It checks reads of the
error, signed cursor and length as needed, and both permissions for
the live ordinal increment. The stopped branch restores RBP and
returns false. [ParseEmpty](../../BtcLean/Impl/ISA/X86/ParseEmpty.lean)
combines this with the parser entry and epilogue. Under the mapped
code, stack, guard and version-zero conditions an empty slice with any
pointer and capacity returns a nil error. Both RETs are checked, and
the only writes are in the parser's 256-byte stack area and the
eight-byte RBP spill below it. This is a parse result. The engine
still has to evaluate the locking script.
Replay with `lake build BtcLean.Impl.ISA.X86.ParseEmpty`.

[NextOneAccess](../../BtcLean/Impl/ISA/X86/NextOneAccess.lean) checks
the live table pointer, first-byte probe, script byte, selected width
and barrier test. With the barrier off, a width-one opcode advances
the cursor and ordinal, publishes its record and clears the data slice.
[ParseIteration](../../BtcLean/Impl/ISA/X86/ParseIteration.lean) proves
that after the successful return, the loop calls Next on the same
receiver and pushes the same return address.
[ParseWidthOne](../../BtcLean/Impl/ISA/X86/ParseWidthOne.lean) proves
termination by the number of remaining bytes. The version-zero parser
returns nil for every represented script shorter than 2³¹ bytes whose
opcodes each consume one byte, given sufficient stack, zero XMM15,
the disabled barrier, live tables and the stated memory permissions.
The constructor separately limits each script to 10,000 bytes. For
example, OP_0 parses successfully even though it leaves a false value
on the stack when executed.
Replay with `lake build BtcLean.Impl.ISA.X86.ParseWidthOne`.

[X86.Next.checked_of_read](../../BtcLean/Impl/ISA/X86/NextSuccessAccess.lean)
also handles direct pushes and each PUSHDATA width. The
[complete parser](../../BtcLean/Impl/ISA/X86/ParseComplete.lean)
checks the remaining suffix after each token. The prefixed push
path saves the selected opcode record in an extra eight bytes at
`child sp - 40`. That slot must be readable, writable and disjoint
from the live tables, script, guard and returned objects.

[X86.NewEngine.returns_complete](../../BtcLean/Impl/ISA/X86/EngineParseComplete.lean)
checks the complete constructor when both slices satisfy
`Spend.Parses`, each fits its capacity and each has at most 10,000
bytes. At least one is nonempty. The locking length differs from 23.
CLEANSTACK, SIGPUSHONLY, MINIMALDATA, WITNESS and the write barrier
are off. The constructor uses four typed allocation responses, zero
XMM15 and a canonical return address. The returned engine still
needs to run Execute. Replay with
`lake build BtcLean.Impl.ISA.X86.EngineParseComplete`.

[BuildWitness.returns_unexpected](../../BtcLean/Impl/ISA/X86/BuildWitnessReturn.lean)
follows the x86-64 helper when the engine has no P2SH marker,
the locking bytes are outside the witness template and the selected
input has a witness. IsWitnessProgram returns to offset 84.
The checked conversion path uses error 63, address 0xad21c8
and length 40. The contract preserves both saved words.
Replay with `lake build BtcLean.Impl.ISA.X86.BuildWitnessReturn`.

[NewEngine.returns_unexpected](../../BtcLean/Impl/ISA/X86/EngineWitnessUnexpected.lean)
starts at the x86-64 constructor entry. Both scripts parse and
at least one is nonempty. WITNESS and BIP16 are on. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and the write barrier are off. When the
locking script matches neither template, a positive witness length
leads to a nil engine and boxed error 63 after four allocations.
The caller checks the same input again before passing both script
headers to the helper. The constructor returns before Execute.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessUnexpected`.

[NewEngine.returns_witnessAbsent](../../BtcLean/Impl/ISA/X86/EngineWitnessAbsent.lean)
checks the x86-64 constructor with WITNESS and BIP16 enabled,
a locking script outside both templates and no witness on the
selected input. The helper returns a nil error. Its frame keeps
the caller fields needed for tokenizer setup and the transaction
copy. The same four allocations suffice. The path audit excludes
the disabled check and the error conversion.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessAbsent`.

[x86-64 IsPushOnlyScript](../../BtcLean/Impl/ISA/X86/PushOnly.lean)
checks the call to Next and the return at offset 91. An opcode
above OP_16 stops the scan. At exhaustion the helper tests the nil
error field. The proof requires a complete parse, the initialized
tables, a disabled barrier and enough stack. It preserves the original
bytes and reads outside the 248-byte frame. A true push-only result
implies the parse assumption.

[returns_all](../../BtcLean/Impl/ISA/X86/PushOnly.lean) also
handles arbitrary suffixes. A non-push returns false immediately,
even if a later token would fail. A truncated push reached by
Next takes the two runtime calls for message construction and
boxing. [ViaFailure](../../BtcLean/Impl/ISA/X86/PushOnlyFailed.lean)
identifies the receiver, failing cursor, helper arguments and
checked false return. This path preserves protected reads
outside the combined frame.
Replay with `lake build BtcLean.Impl.ISA.X86.PushOnly`.

[NewEngine.hashPointer](../../BtcLean/Impl/ISA/X86/EngineHash.lean)
checks the linked comparisons at byte offsets 0, 1 and 22. The
pointer selects the 20-byte payload exactly for a P2SH template.
Under the same parser, memory, allocation and flag restrictions,
`returns_unlessHash` also returns a fresh engine for length 23
when P2SH is off or the template fails. An enabled match still
requires a push-only check on the unlocking script.

On an enabled match with SIGPUSHONLY and CLEANSTACK off,
[requestScriptsHash](../../BtcLean/Impl/ISA/X86/EnginePushPair.lean)
follows the 23-byte test through the push-only call and sets
the marker at engine offset 82. The unlocking script is push-only
and has at most 10,000 bytes. The scanner uses 248 bytes of the
parser reservation, which must miss the first allocation. The proof
ends with a request for the two script headers at return link 824.
So far only the first allocation needs a runtime response.
Replay with `lake build BtcLean.Impl.ISA.X86.EnginePushPair`.

[parseScriptsHash](../../BtcLean/Impl/ISA/X86/EnginePushParsed.lean)
consumes the response to that request, writes both headers and
executes the two parser calls. The marker at offset 82 is still
one when the constructor reaches offset 1316. The parser and
scanner frames must miss both objects while they are live.
Replay with `lake build BtcLean.Impl.ISA.X86.EnginePushParsed`.

[returns_hash](../../BtcLean/Impl/ISA/X86/EnginePushComplete.lean)
follows the enabled match to the constructor return. With WITNESS
and MINIMALDATA also off, the constructor allocates both stacks,
selects the first nonempty script and copies the transaction and
input index. The engine still has the marker at byte 82. The
trace includes the two object and two stack responses. A nil
constructor error leaves the script verdict to Execute.
Replay with `lake build BtcLean.Impl.ISA.X86.EnginePushComplete`.

If P2SH is enabled and the matching output has a non-push-only
unlocking script, [returns_notPushOnly](../../BtcLean/Impl/ISA/X86/EnginePushRejected.lean)
checks the return of a nil engine and error 48. The path allocates
the engine and boxes the final error. Only a failed read in the
scanner uses two extra runtime calls. The constructor returns
before the script pair request. Skipping Execute on that error
agrees with [scriptCheck_notPushOnly](../../BtcLean/Impl/ISA/Spend/PushOnlyFailure.lean).
CLEANSTACK, SIGPUSHONLY and the write barrier are off.
Replay with `lake build BtcLean.Impl.ISA.X86.EnginePushRejected`.

The [x86-64 rejection proofs](../../BtcLean/Impl/ISA/X86/EngineParseRejected.lean)
use two typed object allocations and the `concatstring4` and `convT`
contracts. The constructor returns a nil engine and the packed code 27
error before allocating either execution stack. Both helper calls
use the readable and writable slot 120 bytes below the incoming Next
stack pointer. The conversion reads three saved words in the same
frame. The returned message and box must occupy readable user memory.

CLEANSTACK, SIGPUSHONLY and the write barrier are off, and the locking
length differs from 23. The malformed scriptSig case reads only the
locking length. The malformed scriptPubKey case first checks a
complete scriptSig. Each parsed slice fits its capacity and the
10,000-byte bound. Both proofs select the input and coin at the same
index and use [the independent parse result](../../BtcLean/Impl/ISA/Spend/ParseFailure.lean)
to prove `scriptCheck` rejects for every specification flag set and
witness. Replay with
`lake build BtcLean.Impl.ISA.X86.EngineParseRejected`.

[EngineParsed](../../BtcLean/Impl/ISA/X86/EngineParsed.lean) follows
NewEngine from entry through two successful allocations, both parser
calls and the exit to the script assignment at offset 1316. The selected
scriptSig and caller's scriptPubKey consist of width-one opcodes, each
at most 10,000 bytes. At least one is nonempty and the locking script
length differs from 23. The proof requires CLEANSTACK and SIGPUSHONLY
off, the write barrier disabled, zero XMM15, sufficient stack, readable
tables and script bytes that stay live through allocation. Both objects
must miss the nested parser and tokenizer stack areas. The two nil
parser results follow from checked returns. The engine still needs
its script assignment, stacks and execution.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineParsed`.

[EngineAssign](../../BtcLean/Impl/ISA/X86/EngineAssign.lean) checks
the assignment of the two scripts. An empty scriptSig advances the
index to one. Otherwise the index stays zero.
[EngineStackCall](../../BtcLean/Impl/ISA/X86/EngineStackCall.lean) checks
the two calls to makeslice, including each pushed link and the mapped
24-byte element size. With MINIMALDATA off, the first request asks
for capacity 1003. The second requests 1000.
[EngineStackStores](../../BtcLean/Impl/ISA/X86/EngineStackStores.lean)
checks the zero lengths, capacities and returned pointers at engine
offsets 288 and 320 with the write barrier disabled. With WITNESS off
the constructor branches to tokenizer selection. These results cover
the individual segments on either side of the two runtime calls.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineStackStores`.

[EngineStacks](../../BtcLean/Impl/ISA/X86/EngineStacks.lean) connects
the two calls to makeslice with the earlier object allocations and
parser returns. Under the conditions for `parseScripts`, with MINIMALDATA
and WITNESS also off, `initStacks` reaches tokenizer setup at offset
1724. The first stack stays live through the second allocation. Both
stacks start empty with disjoint backing storage. The runtime contracts
supply fresh storage and preserve live data. The linked instructions
set the headers, select the starting script and test the flags.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineStacks`.

[EngineSelect](../../BtcLean/Impl/ISA/X86/EngineSelect.lean) checks the
index bound and the conditional move that selects byte offset 0 or 24
in the script array. Six vector stores clear 88 bytes, since the last
two overlap by eight. [EngineTokenizer](../../BtcLean/Impl/ISA/X86/EngineTokenizer.lean)
uses the same byte model as RV64 to prove that the tokenizer starts at
byte zero with ordinal minus one and a nil error. At offset 2005 the
transaction copy is next. Replay with
`lake build BtcLean.Impl.ISA.X86.EngineTokenizer`.

[EngineWidthOne](../../BtcLean/Impl/ISA/X86/EngineWidthOne.lean)
proves a successful x86-64 constructor return for scripts of one-byte
tokens, each at most 10,000 bytes, with at least one script nonempty
and a locking script length other than 23. The proof requires sufficient
stack, a disabled write barrier, a readable and protected transaction,
a valid selected input and four successful allocations. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS are off.
[EngineTransaction](../../BtcLean/Impl/ISA/X86/EngineTransaction.lean)
checks all four vector transfers and the input index store. The copy
preserves the input slice header. Preserving the objects behind the
slice requires those addresses in the caller's live set.
[EngineSuccess](../../BtcLean/Impl/ISA/X86/EngineSuccess.lean)
checks the nil witness program test, frame restoration and final RET.
The returned engine is nonnil and the error is nil. Execute still
determines the Script verdict, including rejection of OP_0.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWidthOne`.

[ExecuteInvoke](../../BtcLean/Impl/ISA/X86/ExecuteInvoke.lean) starts
the public x86-64 Execute method with the returned engine in RAX.
The caller supplies a fresh return address in the old link slot.
The checked wrapper reads version zero and a nil debug callback
from the engine. The loop saves the receiver and calls Step, which
checks the selected index before calling Next. The previous parser
and constructor frames cover all 440 bytes of this stack region.
`firstNext` stops at the tokenizer entry. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecuteInvoke`.

[ExecuteReadFirst](../../BtcLean/Impl/ISA/X86/ExecuteReadFirst.lean)
uses the successful constructor return for either selected script.
[ExecuteReadStep](../../BtcLean/Impl/ISA/X86/ExecuteReadStep.lean)
checks the token at a represented byte cursor, independently of
the opcode index and operation count. The Next return reaches
Step at offset 165. [ExecuteReadOpcode](../../BtcLean/Impl/ISA/X86/ExecuteReadOpcode.lean)
then follows the checked call to executeOpcode with the live record,
data pointer, length, capacity and readable payload bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteReadFirst`.

[X86.Execute.pushStep](../../BtcLean/Impl/ISA/X86/ExecutePushPath.lean)
checks the x86-64 call to executeOpcode for opcodes 1 through 78
and payloads of at most 520 bytes. The dispatcher writes the
new depth and all three slice fields, then both opcode calls
return nil to Step. The theorem tracks the byte cursor, ordinal
and operation count separately. It requires spare stack capacity,
a nil Taproot context, an empty conditional stack, MINIMALDATA off
and the write barrier off. Stack growth and the rest of Step
remain separate obligations.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushPath`.

With WITNESS and P2SH enabled, the x86-64 btcd constructor checks
the selected witness length before the push. An empty witness
[continues to Execute](../../BtcLean/Impl/ISA/X86/ExecutePayloadAbsent.lean).
A nonempty one [returns error 63](../../BtcLean/Impl/ISA/X86/ExecutePayloadUnexpected.lean),
including when the payload would itself cast to false. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecutePayloadAbsent` and
`lake build BtcLean.Impl.ISA.X86.ExecutePayloadUnexpected`.

[X86.Execute.returns_pushSequenceAbsent](../../BtcLean/Impl/ISA/X86/ExecutePushAbsent.lean)
and [the unexpected witness case](../../BtcLean/Impl/ISA/X86/ExecutePushUnexpected.lean)
cover the same sequence with WITNESS and P2SH enabled. The selected
witness count determines whether the constructor returns the engine
or rejects the spend before Execute.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushAbsent BtcLean.Impl.ISA.X86.ExecutePushUnexpected`.

[X86.Execute.returns_pushLimitAbsent](../../BtcLean/Impl/ISA/X86/ExecutePushLimitWitness.lean)
checks 1,001 complete nonempty pushes with WITNESS and P2SH on.
The empty selected witness reaches the depth error in Execute.
With a nonempty witness, `returns_pushLimitUnexpected` rejects in
NewEngine. Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushLimitWitness`.

[X86.Execute.returns_pushSequenceOverLimit](../../BtcLean/Impl/ISA/X86/ExecutePushOverLimit.lean)
checks exactly 1,001 complete nonempty data pushes with WITNESS off.
The same loop handles the first 1,000 items. The next dispatch grows
the stack to 1,001. Step boxes error 16 and returns through Execute
without a final pop or Boolean test. The independent evaluator rejects
at the same depth. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecutePushOverLimit`.

The [x86-64 btcd switch](../../BtcLean/Impl/ISA/X86/ExecuteSwitch.lean)
preserves both script headers through the first DropN call.
It checks both overlapping copies and restores the Execute loop.
The next Step starts at depth one and opcode position zero.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSwitch`.

The [x86-64 btcd return](../../BtcLean/Impl/ISA/X86/ExecuteSplitSpend.lean)
checks both pushes and the final stack test at depth two. The
machine flags are zero. The specification requires witness
checking to be disabled or the selected witness to be empty.
The caller supplies the entry layout and reached services.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSplitSpend`.

[X86.Execute.PushReady.dup](../../BtcLean/Impl/ISA/X86/ExecuteDupStep.lean)
reads OP_DUP at the current cursor and checks the linked dispatch
through [DupN(1)](../../BtcLean/Impl/ISA/X86/ExecuteDupOne.lean).
With 1 to 1,000 items in the 1,003-slot stack, fewer than 201
charged operations, guard clearance, a separate 148-byte helper
frame and the write barrier off, Step regains control at +331.
The operation count advances once. The two top headers refer to
the same bytes, including when the source is the unlocking script.
The new depth can be 1,001 before Step checks the limit.

[X86.EngineWitness.KeyHash.hash](../../BtcLean/Impl/ISA/X86/EngineWitnessDigestFinish.lean)
starts from the same selected pair of pushes with the two hash images
and the 20-byte array descriptor loaded. A deterministic newobject
reply checks the caller's +78 link, descriptor and size, zeroes one
fresh object and returns its address. The handler saves the pointer
and calls scriptcrypto.Hash160 at `0x7820e0` with a +103 link. The
slice passed to the callee reads exactly the second unlocking payload.
Both original stack entries remain intact. The proof ends at entry
before any digest is computed.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessDigestFinish`.

[X86.EngineWitness.KeyHash.request](../../BtcLean/Impl/ISA/X86/EngineWitnessHashRequest.lean)
continues the mapped caller through the linked nipN return to +42
and the first call to runtime.newobject at `0x421c20`. The original
signature and key remain on the stack. The saved pointer, length
and capacity come from the popped duplicate. Each saved input byte
agrees with the selected key. The proof checks the +78 return link
and argument address `0x9cfc40`. It stops before interpreting the
descriptor, assigning an allocation or computing a hash.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashRequest`.

[X86.EngineWitness.KeyHash.mapped](../../BtcLean/Impl/ISA/X86/EngineWitnessHashMapped.lean)
uses a [separate layout](../../BtcLean/Impl/ISA/X86/EngineWitnessHashLayout.lean)
that adds the linked opcodeHash160 bytes between NewEngine and
dispatchOpcode. The constructor and Execute run on that memory.
The reached state retains the full executable image at `0x791fe0`
before its first instruction.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashMapped`.

[X86.EngineWitness.KeyHash.sha256Reply](../../BtcLean/Impl/ISA/X86/EngineWitnessShaResult.lean)
uses [ShaReply](../../BtcLean/Impl/ISA/ShaReply.lean) at the checked
Sum256 entry. The model hashes the actual slice, writes 32 bytes
at incoming RSP+8 and saves the three argument words at +40, +48
and +56. All reserved bytes from the stack guard up to the pushed
link may change. For every choice of those bytes, the caller
resumes at Hash160 +48 with the exact digest and both original
stack entries. The SHA-256 computation is an explicit service.
The linked SHA implementation is outside this proof.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessShaResult`.

[X86.EngineWitness.KeyHash.sha256](../../BtcLean/Impl/ISA/X86/EngineWitnessShaEntry.lean)
checks the stack guard and both overlapping MOVUPS stores in the
Hash160 prologue, then reaches crypto/sha256.Sum256 at `0x587d20`.
The program passes the original key slice and pushes Hash160 +48.
The proof checks permissions for the input, return link and 32-byte
stack result area. The separate 20-byte allocation is still zero.
The claim ends at entry, before the SHA-256 implementation runs.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessShaEntry`.

[X86.EngineWitness.KeyHash.ripemd](../../BtcLean/Impl/ISA/X86/EngineWitnessRipemd.lean)
checks Hash160 from +48 through the CALL to scriptcrypto.Ripemd160
at `0x781fc0`. The two MOVUPS copies pass exactly the SHA-256 digest
of the second unlocking item, with length and capacity both 32.
The pushed link points to Hash160 +87. The two original items,
the guard and both outer frame links survive. The wrapper and
its Write and Sum methods are executable in the extended fixture.
This claim stops at the wrapper entry.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessRipemd`.

[X86.EngineWitness.KeyHash.ripemdWriteEntry](../../BtcLean/Impl/ISA/X86/EngineWitnessRipemdEntry.lean)
checks the x86-64 Ripemd160 prologue and the vector stores that
clear the receiver. The linked stores install the five initial
RIPEMD-160 words and set both counters to zero. The CALL to
Write at `0x774720` pushes Ripemd160 +156. The receiver starts
64 bytes above the method's stack pointer and the argument still
contains the complete SHA-256 digest of the second unlocking item.
This proof stops at Write entry.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessRipemdEntry`.

[X86.EngineWitness.KeyHash.ripemdWriteReply](../../BtcLean/Impl/ISA/X86/EngineWitnessWriteResult.lean)
models Write on the actual 32-byte slice. Its response updates the
pending bytes and both counters in the initialized receiver and
spills three words at RSP +8, +16 and +24. The lower stack may
change arbitrarily. The method returns 32 and a nil error at
Ripemd160 +156, with both original items and the caller's saved
links intact. The linked implementation of Write is outside
this proof.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessWriteResult`.

[X86.EngineWitness.KeyHash.ripemdSumReply](../../BtcLean/Impl/ISA/X86/EngineWitnessSumResult.lean)
checks the caller from Ripemd160 +156 through the call to Sum with
an empty twenty-byte output buffer. The modeled response computes
RIPEMD-160 from the receiver's 32 pending bytes. It spills the three
destination words at RSP +16, +24 and +32 and allows arbitrary lower
scratch. At Ripemd160 +187 the returned slice contains the exact
twenty-byte hash of the selected key. The proof covers the linked
caller and uses an explicit model for the Sum method.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessSumResult`.

[X86.EngineWitness.KeyHash.hashReturned](../../BtcLean/Impl/ISA/X86/EngineWitnessHashReturned.lean)
checks the two linked returns after the modeled Sum response. Three
pairs of overlapping vector stores copy the digest to the opcode
handler's stack. The actual RETs resume Hash160 at +87 and
opcodeHash160 at +103. All twenty returned bytes equal HASH160 of
the second unlocking push. Both original script items survive and
the allocated output object is still zero.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashReturned`.

[X86.EngineWitness.KeyHash.hashPublished](../../BtcLean/Impl/ISA/X86/EngineWitnessHashPublished.lean)
checks the x86-64 handler from +103 to +312. The handler reads
its saved allocation pointer, copies twenty bytes and checks
capacity and the write barrier. Four stores leave both scriptSig
items intact and publish the selected key's HASH160 in slot two.
The three primitive responses remain explicit. This result stops
before the opcode handler returns.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashPublished`.

[X86.EngineWitness.KeyHash.hashStep](../../BtcLean/Impl/ISA/X86/EngineWitnessHashStep.lean)
checks the three x86-64 returns from the OP_HASH160 epilogue.
The stored links lead to dispatchOpcode +2437, executeOpcode +624
and Step +331. The caller receives a nil error with the signature,
key and computed digest intact. The stack depth check is next.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashStep`.

[X86.EngineWitness.KeyHash.hashReady](../../BtcLean/Impl/ISA/X86/EngineWitnessHashReady.lean)
checks the x86-64 stack depth after HASH160 and calls Step again.
The live tokenizer now addresses the 20-byte push in the original
locking script. The opcode index and operation count are both two.
The first three stack entries retain all their bytes, including
the computed digest for each choice of primitive scratch.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashReady`.

[X86.EngineWitness.KeyHash.keyHashPushed](../../BtcLean/Impl/ISA/X86/EngineWitnessKeyHashPushed.lean)
checks the direct 20-byte push in the locking script. The fourth
slot points three bytes into that script and has capacity 22.
The two top slices agree byte for byte exactly when the second
unlocking item hashes to the locking commitment. The push returns
to Step +331 at cursor 23 with depth four, opcode index two and
charge two. OP_EQUALVERIFY and OP_CHECKSIG have yet to run.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessKeyHashPushed`.

[X86.Execute.PushReady.enterEqualVerify](../../BtcLean/Impl/ISA/X86/ExecuteEqualCheck.lean)
checks the x86-64 executeOpcode switch on bytes 126 through 153.
Its 28 absolute pointers send 130, 135 through 140 and 143 through
148 to the reserved-opcode test, and all others to the disabled
branch. Outside the range, the code skips the table. With byte
136 at a live cursor and the table loaded, the linked caller
charges one operation and reaches the OP_EQUALVERIFY dispatch
branch. No comparison has run.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteEqualCheck`.

[X86.Execute.memEqual](../../BtcLean/Impl/ISA/X86/ExecuteMemEqual.lean)
checks x86-64 `runtime.memequal` on distinct pointers to two
20-byte ranges. The scalar path reads unaligned words at offsets
zero, eight and twelve. A mismatch on either of the first
two words returns early. The final load overlaps the previous one
by four bytes. The proof checks RET, the result in AL and
preservation of all memory. The caller supplies both arguments.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteMemEqual`.

[X86.EngineWitness.KeyHash.equalReady](../../BtcLean/Impl/ISA/X86/EngineWitnessEqual.lean)
checks the depth after the direct push. Step resumes with four
items at the EQUALVERIFY byte, with ordinal three and count two.
The extended digest fixture installs the comparison helpers, the
enabled-opcode table and both the success and failure data in the
same initial memory as the hash routines. Each modeled primitive
keeps its own independent scratch contents. This step precedes
the comparison.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqual`.

[X86.EngineWitness.KeyHash.equalDispatch](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualDispatch.lean)
checks the x86-64 dispatcher call to opcodeEqualVerify. The
reader consumes opcode 136 at offset 23, and the linked switch
and opcode table lead to the direct call with link +1541.
The engine still holds both unlocking items and both comparison
operands. The latter agree exactly when the key hashes to the
commitment. The caller has charged three operations and the
remaining script is OP_CHECKSIG. The handler has yet to run.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualDispatch`.

[X86.EngineWitness.KeyHash.equalCompared](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualCompared.lean)
follows the two nipN calls from the selected input. The linked
runtime.memequal and its scalar body return to opcodeEqual +118
with a bit in AL. It is one exactly when the twenty-byte digest
matches the commitment. The stack still holds the signature and
key. The Boolean push and verification branch come next.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualCompared`.

[X86.EngineWitness.KeyHash.equalPlaced](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualPlaced.lean)
follows the actual comparison bit in opcodeEqual. A mismatch pushes a nil
slice. A match requests a one-byte array using the mapped descriptor.
The modeled allocator supplies fresh zeroed storage, and the client writes
one. Both paths check the spare slot and disabled write barrier, push the
Boolean and return a nil error to opcodeEqualVerify +37. The wrapper
still has to consume this result.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualPlaced`.

[X86.EngineWitness.KeyHash.equalTested](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualTested.lean)
checks the call to abstractVerify after opcodeEqual returns. The caller supplies
the OP_EQUALVERIFY record, the engine and error code 21. PopBool calls
nipN to remove the just-pushed slice and returns the HASH160 comparison
in AL at abstractVerify +42. The remaining two slots still point to the
original signature and public key.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualTested`.

[X86.EngineWitness.KeyHash.equalDecision](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualDecision.lean)
checks both outcomes of the popped Boolean. A match returns nil through
two checked returns to dispatch +1541. A mismatch calls concatstring2
with both pinned fragments of `OP_EQUALVERIFY failed`. The name and
interface table come from the linked image. The error descriptor's
24-byte size is a fixture word. This result ends before the string
response and error conversion.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualDecision`.

[X86.EngineWitness.KeyHash.equalVerified](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualVerified.lean)
checks both linked returns to dispatch +1541. A match returns nil.
On mismatch a modeled string service copies the two supplied strings
to window 6. The checked caller builds error 21, and a local wrapper
uses the existing convT model to copy all 24 bytes to window 5.
These ABI models spill the two string pointers at SP+16 and SP+32
or the type and source at SP+8 and SP+16, respectively. Both allow
independent scratch contents from 0x7000 up to the pushed link.
The linked epilogues then return the error table and object, with
the complete message and both unlocking items intact.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualVerified`.

[X86.EngineWitness.KeyHash.equalFinished](../../BtcLean/Impl/ISA/X86/EngineWitnessEqualFinished.lean)
checks the two epilogues to Step +331. On mismatch the next three
linked returns carry the error table, copied error 21 and full message
back to the Execute caller at 0x5000. On a match the interpreter
advances to byte 24 with ordinal four and charge three. Both original
unlocking items remain and the actual next byte is OP_CHECKSIG.
The proof stops before signature checking.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessEqualFinished`.

[X86.EngineWitness.KeyHash.checkSigDispatch](../../BtcLean/Impl/ISA/X86/EngineWitnessCheckSigDispatch.lean)
reads the last opcode and charges the fourth operation. The dispatcher
calls 0x792360 and pushes dispatchOpcode +2543 with the script cursor
at 25, opcode index four and both original scriptSig slices intact.
This stops before executing the signature handler.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessCheckSigDispatch`.

[X86.EngineWitness.KeyHash.checkSigLoaded](../../BtcLean/Impl/ISA/X86/EngineWitnessCheckSigLoaded.lean)
adds opcodeCheckSig and three signature routines to the selected
caller layout. Their pinned bytes, nipN and the stack guard survive
to the same reached entry at 0x792360. This proof supplies the
code required for continuing the checked trace.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessCheckSigLoaded`.

[X86.EngineWitness.KeyHash.checkSigPopped](../../BtcLean/Impl/ISA/X86/EngineWitnessCheckSigPopped.lean)
follows both linked `nipN` calls inside `opcodeCheckSig` on a matching
commitment. The first returns the public key and the second returns the
signature. The main stack is empty at +113. Both pointers, lengths and
capacities match the original pushes, and all their bytes remain readable.
This checkpoint precedes verifier selection and signature validation.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessCheckSigPopped`.

[X86.EngineWitness.KeyHash.installedRequest](../../BtcLean/Impl/ISA/X86/EngineWitnessInstalled.lean)
reaches the first HASH160 allocation request on x86-64 from any
memory containing the selected input, script bytes, linked text and
data. It retains the original engine transaction fields and script
headers at the HASH160 call. The script switch resets the code
separator and the two counted dispatches preserve it. The original
loader specializes this result's setup with zero-filled gaps.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessInstalled`.

[X86.EngineWitness.KeyHash.installedHash](../../BtcLean/Impl/ISA/X86/EngineWitnessInstalledHash.lean)
keeps the transaction header, both script headers and the code
separator through HASH160 publication. It uses the checked client
calls and returns with explicit replies for allocation, SHA-256
and RIPEMD-160 Write and Sum. Each primitive receives its own
independent scratch choice. The upper engine fields are recovered
from the same checked allocation request and stack update.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessInstalledHash`.

[X86.Execute.enterBase](../../BtcLean/Impl/ISA/X86/ExecuteCheckSigEnter.lean)
starts at opcodeCheckSig +113 with the two slice headers in the
return registers and saved slots. Given a nonempty signature, zero
flags and the nil program and Taproot fields, the linked code takes
the legacy path. Two copies of the same 37-byte loop and tail write
within separate 288-byte objects. The call reloads the key, forwards
the signature and saves the +2010 return link. This path ends at
the constructor entry before running its body.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteCheckSigEnter`.

[X86.EngineWitness.KeyHash.installedEqual](../../BtcLean/Impl/ISA/X86/EngineWitnessInstalledEqual.lean)
retains the original transaction header and reset separator through the
commitment push and linked EQUALVERIFY call on the installed image. The
comparison, Boolean publication and pop use the same reached stack for
every earlier primitive scratch choice. The result ends at the matching
return or at the request to construct the mismatch message.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessInstalledEqual`.

[X86.EngineWitness.KeyHash.baseVerifier](../../BtcLean/Impl/ISA/X86/EngineWitnessBaseVerifier.lean)
continues from the matching EQUALVERIFY through the CHECKSIG call,
both indexed pops and the legacy branch. The two clearing loops precede
the CALL with link +2010. Both arguments retain their exact pushed bytes,
with the constructor's transaction header and code separator preserved.
The theorem also applies over an installed background memory. It stops
at the mapped verifier constructor before parsing either argument.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessBaseVerifier`.

[X86.EngineWitness.KeyHash.verifierTransaction_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierTransaction.lean)
uses the block weight bound to fit the transaction's records and script
arenas. The x86-64 btcd run preserves the nested inputs and outputs and
all eight header words copied into the engine. Its selector, locking
script, zero separator and nil caches reach the constructor with the
signature and key. Six additional methods are mapped for the next calls.
The fixture represents the stripped transaction with nil witness slices.
This result stops before signature parsing.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierTransaction`.

[X86.Execute.enterValueParser](../../BtcLean/Impl/ISA/X86/ExecuteBasePath.lean)
follows the actual x86-64 btcd constructor and parser prologues. The
288-byte result uses the same loop as CHECKSIG. Two 112-byte records
share a second sequence of vector stores. Both stack checks use the
incoming goroutine guard. The calls save links at +143 and +118 and
forward all six slice words to `parseBaseSigAndPubkey`. This path stops at
its entry before inspecting either value.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteBasePath`.

[X86.EngineWitness.KeyHash.verifierParser_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierParser.lean)
applies the two checked parser calls to a matching key hash. The same
engine carries the stripped transaction, clear flags and active script
index one. Both original slices remain readable, the seven argument
words are spilled and all three live links are retained. The claim
ends at `parseBaseSigAndPubkey`, before interpreting the hash type
or inspecting the signature and key.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierParser`.

[X86.EngineWitness.KeyHash.verifierEncoding_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierEncoding.lean)
checks the x86-64 parser's guard and nonempty signature test, then reads the
actual last byte and saves the hash type. With verification flags clear,
the linked call to `checkSignatureEncoding` pushes the parser's +269
return address and passes the original signature pointer and capacity.
The length and all visible bytes match `signature.data.dropLast`, even
when this prefix is empty. The engine still carries the selected stripped
transaction. This result stops before the encoding check executes.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierEncoding`.

[X86.EngineWitness.KeyHash.verifierKey_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierKey.lean)
checks both x86-64 encoding routines on the original receiver with flags
clear. The signature check tests bits 6, 7 and 11. The key check tests
bits 15 and 11. Both return nil without inspecting the payloads.
The linked parser reloads the same key slice twice, first for
`checkPubKeyEncoding` and then for `ECDSAPubKeyParses`. Both arguments,
the saved hash type and the selected transaction remain available at the
latter call with return link +331. This reaches the parser before any
cryptographic result.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierKey`.

[X86.EngineWitness.KeyHash.verifierParsed_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierParsed.lean)
tracks the selected input across the two external ECDSA parsing
services. The replies read the actual incoming slice and model a
pointer spill and arbitrary lower scratch. The linked branch at +331
skips the second call on key failure. Otherwise it passes the signature
without its final byte, with the original capacity, to the second
service. [KeyHashParses](../../BtcLean/Impl/ISA/Spend/KeyHashParses.lean)
uses SEC1 parsing and lax DER. Trailing bytes are permitted. Zero and
out-of-range scalars fail. Either failed parse precludes verification
for every digest. The proof stops before the caller returns, without
executing either crypto primitive or assuming an ECDSA verdict.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierParsed`.

[X86.EngineWitness.KeyHash.verifierReturned_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierReturned.lean)
follows both key and signature failure paths and the successful
signature branch through the checked RET to `parseBaseSigVerifier`
at +118. The transaction fixture maps the file-backed Go interface,
interface table, string header and text, preserving their bytes
through the modeled services and checked callers. On success the
return carries the original hash method with a nil interface.
A non-nil interface precludes independent ECDSA verification for
any digest, even if the original method byte was zero. The two
crypto parse primitives remain modeled. The parser's return
does not establish that the key signed the transaction.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierReturned`.

[X86.EngineWitness.KeyHash.verifierSelected_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierSelected.lean)
tests the returned Go interface tag at `parseBaseSigVerifier` +118.
A non-nil error reaches +423 with the original object. A nil result
selects script one of two at the measured engine, checks the zero
separator and the actual signature capacity, and reaches +252.
The signature prefix may be empty. No digest or signature verdict
is assumed. Both paths stop before the caller writes its record.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierSelected`.

[X86.Execute.parseBaseResult](../../BtcLean/Impl/ISA/X86/ExecuteVerifierReturn.lean)
starts at either result path of `parseBaseSigVerifier` on x86-64.
Both clear the same 112-byte area and return to `newBaseSigVerifier`
at +143. Failure preserves the error interface. Success writes the
receiver, full signature, reduced signature, key and script headers,
and four-byte method before returning nil. `Execute.recordWords`
reads the fields back. The claim is local to the selected branch,
its arguments and stack access.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteVerifierReturn`.

[X86.EngineWitness.KeyHash.verifierRecord_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierRecord.lean)
reaches the checked return to `newBaseSigVerifier` +143. The successful
record stores the engine, full signature, shortened signature, key,
25-byte script and method. The error branch returns a cleared record
and both error words. The tag distinguishes these paths even when the
method is zero. `VerifierRecord.transaction`, `.program` and `.slices`
recover the selected body and input bytes after the return.
`VerifierRecord.rejected` excludes verification for every digest when
parsing fails. The two crypto parsing replies remain modeled.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierRecord`.

[X86.Execute.selectedResult](../../BtcLean/Impl/ISA/X86/ExecuteConstructorBranch.lean)
checks the x86-64 constructor from +143 to +303 on failure or +361 on
success. Both local copies retain all fourteen words. `copySites`
also checks the third copy at +426 for later publication.
[localCopies_same](../../BtcLean/Impl/ISA/X86/ExecuteConstructorSame.lean)
and `SameFields.method` recover the two records'
matching fields and four-byte hash method. The constructor's return
remains a separate obligation.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteConstructorSame`.

[X86.Execute.constructorReturn](../../BtcLean/Impl/ISA/X86/ExecuteConstructorReturn.lean)
checks the x86-64 constructor through its return to
`opcodeCheckSig` +2010. Both paths use the same 36-byte loop and tail,
clearing all 288 output bytes. A nil interface selects tag one and the
entire verifier. Failure leaves the output zero and forwards both error
words. The local theorem takes the actual parser's +143 return state,
mapped constructor and stack premises.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteConstructorReturn`.

[X86.EngineWitness.KeyHash.verifierConstructed_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierConstructed.lean)
reaches the actual x86-64 CHECKSIG +2010 return link on both parse
outcomes for a selected input of a weight-bounded block. The caller
reads a zeroed object on failure or a tagged record with the selected
script, measured slices and original method on success. The nil test
distinguishes success even with method zero. The two explicit parsing
services remain modeled, with arbitrary stack scratch. This stops before
the caller chooses a verification path or computes a signature hash.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierConstructed`.

[X86.Execute.copiedResult](../../BtcLean/Impl/ISA/X86/ExecuteObjectMove.lean)
checks the x86-64 handler from the constructor return at +2010.
Two linked 69-byte regions each copy 36 words, first from the caller's
result area to SP+728, then to the active verifier at SP+424. The
original interface selects +2318 for verification setup or +2214 for
error handling. This local result requires a mapped handler and caller
frame and ends before either subsequent call.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteObjectMove`.

[X86.EngineWitness.KeyHash.verifierCopied_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierCopied.lean)
checks both copies and the interface test at the selected x86-64
CHECKSIG. The receiver and signature length come from the original
saved slots. The active object at SP+424 contains the engine and
the actual signature, key and locking script headers on parse success.
A parse error leaves it entirely zero and rules out independent ECDSA
verification for every digest. Both branches stop before the next call.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierCopied`.

[X86.EngineWitness.KeyHash.verifierRouted_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierRouted.lean)
checks the x86-64 CALL at each target of the parser error test.
Successful parsing supplies the copied verifier, including the full
25-byte program, and saves +2331. The other arm saves the parse error
and requests a 24-byte script error, pushing +2245. Both calls retain
the original transaction. The classifier and descriptors are loaded.
The proof stops before either callee executes.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierRouted`.

[X86.EngineWitness.KeyHash.verifierClassified_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierClassified.lean)
reaches the x86-64 CHECKSIG result test at +2347 with zero on a
parse error. The modeled allocator supplies a fresh zeroed 24-byte
object. The external `errors.As` response covers only the linked
`*errors.errorString` and the concrete `txscript.Error` target. It
compares their actual type words, spills the four arguments and
preserves the link. The two services have independent lower-stack
contents. The checked caller reloads the receiver and signature length
and skips the verifier. Successful parsing stops at the verifier entry.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierClassified`.

[X86.EngineWitness.KeyHash.verifierStored_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierStored.lean)
extends the x86-64 CHECKSIG parse-error path through the nil push.
The linked handler checks the witness field, flags, main stack
capacity and barrier before publishing the empty slice. Its RET
uses dispatch+2543, and both enclosing returns reach Step+331
with cursor 25, opcode index four and four charged operations.
The proof covers all earlier admitted scratch choices. Successful
parsing remains at the verification call.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierStored`.

[X86.EngineWitness.KeyHash.verifierRejected_of_weight](../../BtcLean/Impl/ISA/X86/EngineWitnessVerifierRejected.lean)
follows the x86-64 CHECKSIG parse-error path through the depth test,
the terminal DropN call and the condition check. The nil item pops
false without a data read. Both conversions use the same explicit Go
responder. The public Execute RET restores the original caller with
error 10 and depth zero. Successful parsing still stops at the linked
verification call.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessVerifierRejected`.

[Spend.KeyHashFixture.xParseReject_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashFailedParseX86.lean)
checks the x86-64 btcd rejection for a matching key hash with clear
flags and a failed key or signature parse. The same selected transaction
input and spent script determine both calls. The modeled Go, hash and
parser services lead to a checked public return with error 10. The
observed RAX nil test agrees with the independent Script result.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashFailedParseX86`.

[Spend.KeyHashFixture.xLegacyDigest_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyX86.lean)
reaches the x86-64 btcd verifier after both modeled parsers accept
and the key hash matches. RAX points to the receiver that supplies
the engine, transaction, selected input and four byte slices. The
full signature supplies the deletion pattern. The shorter prefix,
key and legacy digest determine the Script verdict with clear flags.
The checked path ends at the call, before the verifier executes.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyX86`.

[Spend.KeyHashFixture.xLegacyBase_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBaseX86.lean)
checks the x86-64 btcd verifier wrapper through the linked call to
`baseSigVerifier.Verify`. Tag one selects the embedded receiver at
the original pointer plus eight. The checked call pushes the +61
link, retaining BP and the two outer links. The four slices and
selected transaction still determine the legacy digest used by
Script. The proof stops at the first instruction of the base method.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBaseX86`.

[Spend.KeyHashFixture.xLegacyRemoval_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyRemovalX86.lean)
checks the linked base method through its +69 call to
`removeSignature`. The reached six argument registers hold the exact
25-byte script and the original signature, including its method byte.
The receiver and the represented transaction survive both prologue
stores and the pushed link. Script's deletion function computes the
expected signing code from those arguments. The proof stops at the
first instruction of the removal helper.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovalX86`.

[Spend.KeyHashFixture.xLegacyPattern_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPatternX86.lean)
follows the checked +48 call to `pushEncoding` and its three signed
length tests. Payloads of 1 through 75 bytes need one header byte,
76 through 255 need two, and 256 through 520 need three. The linked
`runtime.makeslice` call receives the mapped byte type, zero length
and the exact encoded capacity. Both original slice arguments and
the selected return link survive in the reached frame. This proof
stops before the allocator reply.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPatternX86`.

[Spend.KeyHashFixture.xLegacyHeader_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyHeaderX86.lean)
models `runtime.makeslice` for the reached byte descriptor, zero
length, measured capacity and corresponding link. The response
clears that capacity in fresh storage and permits arbitrary lower
stack contents. From the actual return site the linked stores
write the direct length, PUSHDATA1 with its length, or PUSHDATA2
with a little-endian length. The independent header agrees at
every byte. At +247 the caller has reloaded the full signature
length and capacity, before appending the signature itself.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyHeaderX86`.

[Spend.KeyHashFixture.xLegacyFind_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyFindX86.lean)
checks the no-growth branch at +247 and the linked call to
`runtime.memmove`. The modeled move takes its source, destination
and count from the measured registers, leaves the rest of memory
unchanged and uses the +325 link. The checked encoder returns
to +48 in `removeSignature`, which passes the original locking
script and complete signature push to `findAndDelete` with link
+77. The independent deletion rule on those two argument slices
gives the signing code. The machine proof ends at the deletion
routine's entry.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyFindX86`.

[X86.Execute.smallMemEqual](../../BtcLean/Impl/ISA/X86/ExecuteSmallEqual.lean)
checks the scalar Go byte comparison on distinct addresses.
For one to seven bytes, each low address byte must be at most 248
and each eight-byte load must be readable. The checked shift
discards the extra bytes. For eight to 63 bytes, the final word
can overlap the preceding read. In both cases AL reports exactly
whether the requested bytes agree, and memory is unchanged.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSmallEqual`.

[Spend.KeyHashFixture.xLegacyScan_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScanX86.lean)
checks the x86-64 btcd `findAndDelete` entry, its saved arguments
and the call to `runtime.makeslice` with length zero and capacity 25.
The same bounded allocation model supplies fresh storage, with a
separate private stack choice for each allocation. The linked return
at +101 clears both cursors, the output length and the change flag.
At +153 the original script, complete signature push, goroutine
guard, code and earlier links remain readable. The subsequent
comparison and token scan follow this entry point.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScanX86`.

[X86.EngineWitness.KeyHash.FindMarked.resume](../../BtcLean/Impl/ISA/X86/EngineWitnessFindResume.lean)
checks the x86-64 btcd call to `scriptOpEnd` at +506 from
`findAndDelete`. The reached cursor and the original program
determine the next position. At offset two the helper checks that
the 20-byte push fits and returns 23. The other four starts advance
by one. At 25 the helper returns minus one without reading another
script byte. The return at +527 either reloads the saved output,
cut and deletion flag for +153 or reaches the final test at +536.
This local proof starts after the comparison at the current cursor.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessFindResume`.

[X86.EngineWitness.KeyHash.FindTesting.advance](../../BtcLean/Impl/ISA/X86/EngineWitnessFindAdvance.lean)
checks the length guard and both slice checks in the x86-64 btcd
`findAndDelete` prefix test. Fitting patterns reach the linked
`runtime.memequal`, including the checked eight-byte loads for
patterns shorter than a word. Its returned low byte selects a new
test only when the complete signature equals the hash at byte two.
This 21-byte match leaves two bytes at 23, so the repeated test
fails the length check. The opcode reader then advances to the
next boundary or selects the final branch. The proof starts
with the output prefix saved by the preceding copy.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessFindAdvance`.

[X86.EngineWitness.KeyHash.FindAt.scan](../../BtcLean/Impl/ISA/X86/EngineWitnessFindScan.lean)
The x86-64 btcd deletion loop starts at +153 and scans the five token starts
of the 25-byte key hash script. Each append uses the checked cursor difference
and a bounded runtime.memmove reply over the two real buffers. Deleting the
push at offset two requires the entire signature, including its hash method,
to equal the commitment. At +536 the output contains the four retained bytes
in this case and the original 25 otherwise. Both caller returns remain ahead.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessFindScan`.

[X86.EngineWitness.KeyHash.FindAt.removed](../../BtcLean/Impl/ISA/X86/EngineWitnessRemoved.lean)
The flag test selects the original script or the separate four-byte
result. On a hit, the final runtime.memmove reply appends an empty
suffix at the measured destination, with the real +703 link.
The checked findAndDelete epilogues return to removeSignature +77.
The saved original length and the returned length determine DIL before
the second RET reaches the legacy base verifier at +69. The claim starts
at the initialized scan, with the original call and allocator evidence.
It ends before the signing digest is computed.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessRemoved`.

[Spend.KeyHashFixture.xLegacyRemoved_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyRemovedX86.lean)
The selected x86-64 btcd transaction reaches the legacy base verifier
after the linked signature-removal and deletion returns. For a matching
key hash and successful parser replies, the slice contains exactly the
script code from deleting the canonical push of the full signature.
Both allocator scratch choices remain independent. The modeled byte moves
operate on measured ranges. The low flag byte, original receiver, links
and protected transaction memory survive at +69. This proof ends before
the client computes the digest or verifies the signature.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovedX86`.

[Spend.KeyHashFixture.xLegacyHash_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyHashX86.lean)
The measured x86-64 btcd removal result reaches calcSignatureHash.
The base verifier reloads the parsed method and the engine containing
the original transaction, then pushes its +101 link. At entry, all
eight transaction words and both tables match the selected transaction.
The script argument retains the exact deletion result. This includes
the two earlier allocator responses under independent scratch choices.
The claim stops before digest computation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyHashX86`.

[Spend.KeyHashFixture.xLegacyBranch_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBranchX86.lean)
The linked x86-64 signing prologue saves the original hash method
and tests its five low bits. For SINGLE it compares the selected
index with the output count in the engine's transaction. If the
index is at least that count, execution reaches +75. Every other
case reaches +107 with the returned script and transaction intact.
Both ordinary signing helpers and the 32-byte array descriptor
are mapped at these points. The allocation and digest are still ahead.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchX86`.

[Spend.KeyHashFixture.xLegacySingle_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySingleX86.lean)
The x86-64 branch for SINGLE without a paired output calls
runtime.newobject with the linked 32-byte array descriptor.
The explicit service returns fresh zeroed storage, with an
independent choice of private stack below the caller's link.
At +87 the client writes one byte, sets length and capacity
to 32 and returns through the saved +101 link. Reading the
actual result gives the independent legacy signing digest.
This proves neither the allocator internals nor an ECDSA verdict.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySingleX86`.

[Spend.KeyHashFixture.xLegacyStrip_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyStripX86.lean)
covers every case except SINGLE without a corresponding output.
The checked +117 call passes the signature deletion result and opcode
171. The filter saves the original slice, clears its 88-byte receiver
and calls ScriptTokenizer.Next with its link to +198. This proof stops
at that first tokenizer entry, before the separator test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyStripX86`.

[Spend.KeyHashFixture.xLegacyStripped_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyStrippedX86.lean)
checks each call of ScriptTokenizer.Next and each opcode comparison.
The payload of a direct push is skipped as a unit. Thus byte 171
inside the hash never triggers separator removal. After the stopped call
the nil output makes the filter reload its saved input header and RET
to calcSignatureHash +117. The returned slice agrees byte for byte
with removeCodeSeparators for either signature deletion outcome.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyStrippedX86`.

[Spend.KeyHashFixture.xLegacyClone_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCloneX86.lean)
continues the returned filter slice to the linked shallowCopyTx call.
The saved header, transaction and input index remain in the signing
frame. The helper checks its stack, clears 64 bytes and reaches
runtime.makeslice with the selected transaction’s input count and
link +82. Separate checked blocks identify the other three call sites
and their descriptor constants. The composed path stops before the
first allocation reply.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCloneX86`.

[X86.Execute.cloneRequest](../../BtcLean/Impl/ISA/X86/ExecuteCloneRequest.lean)
starts at shallowCopyTx +122 with an output table pointer, a saved
input table pointer and the two saved counts. The checked stores
copy version and locktime, then the +266 call preserves both tables
and bounds in the local header. Its length and capacity come from
the original transaction. A separate block at +266 checks the first
loop cursor and the source table. These local results leave the
allocation replies and the record copy loop open.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteCloneLoop`.

[Spend.KeyHashFixture.xLegacyTyped_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTypedX86.lean)
reads both transaction types and both pointer types in the selected
x86-64 fixture. The first makeslice request carries the original input
count in both length registers. Its modeled response uses the actual
descriptor size, checks the pointer prefix and clears the requested
bytes. Only that data range gets fresh permissions. The response may
change private stack bytes below the saved link. This endpoint precedes
the second table request.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTypedX86`.

[Spend.KeyHashFixture.xLegacyInputs_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputsX86.lean)
follows the two pointer-table grants through the checked local header
stores and the input-record grant. Each modeled allocator reply allows
its own arbitrary private scratch. The live version, lock time, lengths
and capacities refer to the original transaction, including zero outputs.
The checked +320 loop test has index zero and no published pointers.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsX86`.

[Spend.KeyHashFixture.xLegacyInputRows_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputRowsX86.lean)
uses the live x86-64 input cursor to load each original pointer. Six
vector moves copy the 96-byte record before a separate table bound
and barrier check permit publication. The actual +320 test ends the
loop at the original count. The fourth modeled response preserves all
input pointers and row bytes, including the case of zero outputs. This
result stops at +598 before the first output test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputRowsX86`.

[Spend.KeyHashFixture.xLegacyOutputs_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputsX86.lean)
reads the original output table and length at x86-64 +598. The
checked +640 test exits immediately for an empty table. Otherwise
the helper reads four words, stores the amount and both slice bounds,
then checks the barrier before storing the script pointer. The local
table bound and second barrier guard publication. All original input
records remain in order at +807 before the final header copy.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsX86`.

[Spend.KeyHashFixture.xLegacyCopied_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCopiedX86.lean)
The x86-64 copy helper transfers its eight local words from +136 to
the adjacent result area at +72. The checked loads zero-extend the
version and lock time, and carry both new tables with their lengths
and capacities through the return to +148. The original transaction,
selected program, method and index survive all four allocator replies.
The caller has yet to edit the copied inputs or hash the message.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCopiedX86`.

[Spend.KeyHashFixture.xLegacyCursor_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCursorX86.lean)
At x86-64 +148 the caller writes its eight returned fields into a
temporary header. Four vector transfers form the working header. The
intervening word at +136 retains the program pointer. Five loads
recover the input count, three script words and original selected
index. The first +300 test sees cursor zero and both unedited arrays.
The separate exhausted-count branch reaches +443.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCursorX86`.

[Spend.KeyHashFixture.xLegacyScripts_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScriptsX86.lean)
The x86-64 caller visits each copied input at +300. It compares the
index with the selected position, checks the table bound and edits
the script header under the four existing grants. The saved program
pointer, actual length and capacity go to the selected input. Every
other row receives a nil slice. At +443 the copied sequences and
outputs still have their original values.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptsX86`.

[Spend.KeyHashFixture.xLegacyMode_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyModeX86.lean)
The x86-64 signing caller reloads the masked method at +443. NONE
writes zero outputs and starts the sequence loop at +897. SINGLE
checks the actual output capacity, retains the selected index plus
one and reaches +736. Other modes keep the full output count and
reach +521. No sequence or output record has changed at these points.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyModeX86`.

[Spend.KeyHashFixture.xLegacyBlanked_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBlankedX86.lean)
The x86-64 SINGLE loop checks the index twice. The first table
read selects the amount set to minus one. The second selects the
same output for its empty script. The selected output remains
intact, including at index zero. Both active sequence loops receive
the original input count, while other modes reach +521 directly.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBlankedX86`.

[Spend.KeyHashFixture.xLegacySequences_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySequencesX86.lean)
The x86-64 sequence tests at +832 and +897 visit the original
input count. Both loops skip the selected row and check the
working length again before clearing the four-byte sequence in
each other row. The checked exits meet the unchanged path for
other methods at +521, before testing ANYONECANPAY.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySequencesX86`.

[Spend.KeyHashFixture.xLegacyInputSlice_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputSliceX86.lean)
The x86-64 bit test at +521 reads the full saved method. When
ANYONECANPAY is set, both unsigned slice guards precede the
three stores of the selected address, length one and remaining
capacity. Both paths reach +593 with the same edited rows and
output slice, before requesting a digest buffer.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputSliceX86`.

[Spend.KeyHashFixture.xLegacyPreimage_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPreimageX86.lean)
At +593 the working transaction still refers to the measured script
bytes. The version, lock time, edited inputs and outputs and saved
four-byte method give exactly the legacy preimage and digest on the
ordinary path when read through the Lean codec. This result describes
the reached memory. Execution of the linked serializer and hash
driver remains a separate obligation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPreimageX86`.

[Spend.KeyHashFixture.xLegacyBuffer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBufferX86.lean)
The x86-64 caller passes the mapped 32-byte array descriptor and
pushes +605. The explicit allocator contract checks the actual
type, stack guard and return word. Its reply clears the measured
array and permits arbitrary private stack use. The checked caller's
working message, all four copy arrays, script stores and method
remain intact. Execution stops before setting up the hash writer.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBufferX86`.

[Spend.KeyHashFixture.xLegacyWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyWriterX86.lean)
The checked x86-64 caller stores the callback pointer, working
transaction address and four-byte method after allocating its
result buffer. The +668 link and the closure in AX reach the
linked DoubleHashRaw entry. Reading through AX gives the expected
legacy preimage and digest via the Lean codec. The driver, callback
and nine wire routines are mapped and executable. Execution of
the driver and callback remains a separate obligation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyWriterX86`.

[Spend.KeyHashFixture.xLegacyHashState_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyHashStateX86.lean)
The x86-64 driver saves the closure and old BP around the +668
link and clears its 32-byte result. Its call to newobject supplies
the linked digest type. A scoped successful runtime response zeroes
120 fresh bytes, allows independent stack scratch and returns at
+54. The executable mapping adds only Reset, Sum and Write. All
three are readable and remain outside every transaction grant.
Earlier checked traces lift without changing data permissions.
The linked assertion points at three initial zero cache words.
This claim stops before Reset executes.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyHashStateX86`.

[Spend.KeyHashFixture.xLegacyReset_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyResetX86.lean)
The x86-64 driver saves the digest pointer and calls Reset. Its
zero variant byte selects the SHA-256 arm. The four packed stores
and two cleared counters produce the independent initial words
and a zero tail through the end of the 120-byte record. The actual
RET reaches +69 with the old BP, closure argument, header and
linked methods intact. The claim stops before the writer lookup.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyResetX86`.

[Spend.KeyHashFixture.xLegacyAssertion_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyAssertionX86.lean)
At +69 the x86-64 driver reads the initial cache pointer and its
zero mask. The observed hash from the hash table agrees with the
concrete digest pointer type. Every such index selects the empty
first slot. Its nil type field causes the checked call to the
linked runtime.typeAssert. Both actual arguments and the +140
link are read back at entry, before any runtime response.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyAssertionX86`.

[Spend.KeyHashFixture.xLegacyTable_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTableX86.lean)
At the reached miss the scoped runtime.typeAssert service models a
successful lookup that leaves the startup cache unchanged. Runtime
metadata is opaque. The response spills both arguments, permits
independent lower stack contents and supplies one fresh 32-byte
writer table. The interface and method come from the linked assertion
and hash table. The +140 continuation retains the actual closure,
initial digest and code for Write. No hash or Script result comes
from the service. The callback has yet to run.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTableX86`.

[Spend.KeyHashFixture.xLegacyCallback_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCallbackX86.lean)
The x86-64 driver reloads its saved closure and digest. CALL RCX
uses the address from the closure and stores the +165 continuation.
The callback receives the edited transaction and four-byte hash
type through DX. The AX and BX pair references the linked Write
method and the initialized digest. Reading those captures gives
the independent signing preimage. The claim stops before the first
callback instruction and does not establish machine serialization.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCallbackX86`.

[Spend.LegacyHashExample.signedAll_publicX86](../../BtcLean/Impl/ISA/Spend/LegacyHashAllX86.lean)
and its invalid-signature counterpart
apply the regular signing path to the third input of two weighted
SIGHASH_ALL transactions. Both public keys and signatures parse.
The signed transaction returns nil and keeps the true byte. The
changed scalar gives error ten through the mapped interface. Both
restore the actual caller with depth zero.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashAllX86`.

[Spend.KeyHashFixture.xOrdinaryExecute_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashOrdinaryPublicX86.lean)
uses the actual ordinary x86-64
signing return to recover the verifier's key, signature prefix
and transaction digest. The modeled ECDSA primitive uses those three
slices. Four checked returns deliver its verdict to CHECKSIG under
each earlier scratch choice. The two public outcomes agree with Script
for parsed operands with a matching key hash in regular signing modes.
A zero private stack at each service gives a concrete return,
including the depth-zero test and either a nil interface or error ten.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicX86`.

[Spend.KeyHashFixture.xLegacySigner_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySignerX86.lean)
checks the x86-64 signing routine's
result copy and return through the saved +101 link. Under each
prior scratch choice the returned slice points to the allocated
32 bytes and contains the independent legacy digest. The CHECKSIG
caller and parsed inputs originate at the same invocation.
The signature primitive follows this return.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySignerX86`.

[Spend.KeyHashFixture.xLegacyDriver_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyDriverX86.lean)
checks two 32-byte copies in the x86-64
double-hash driver. The first goes to a temporary and the second
to the signing routine's result slot. The return restores the
measured caller at +668. Its stack pointer addresses the complete
legacy digest for each prior service choice. The actual transaction
body entry supplies the initial memory for the release, the binary
writer and its method submission. Every later update in this interval
preserves reads outside the driver stack and its measured objects.
Separate checked blocks
cover the signer's result-pointer load, final copy and return under
their register, memory and link premises.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyDriverX86`.

[Spend.KeyHashFixture.xLegacySecond_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySecondX86.lean)
uses the original x86-64 Sum256 effect and
ABI under the second call's measured entry, stack guard, receiver
slice and +187 return link. The SHA service writes the 32-byte digest
and three adjacent argument words with arbitrary private stack bytes
below its link. The value at the returned RSP agrees with the selected
ordinary legacy digest. The original caller slots and signing image
remain available before the driver copies its result.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySecondX86`.

[Spend.KeyHashFixture.xLegacySum_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySumX86.lean)
checks the x86-64 driver's Sum call with an empty prefix.
The SHA service reads the reached stream and returns a fresh 32-byte
slice with capacity 32. It assumes ordinary stack capacity and this
allocation, allowing independent private stack bytes and the actual
four argument spills. The +182 continuation forwards the slice to the
linked SHA-256 routine. Hashing its contents gives the legacy signing
digest. The service at this second call and the driver's result
transfers remain outside this claim.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySumX86`.

[Spend.KeyHashFixture.xLegacyMessage_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyMessageX86.lean)
covers the last x86-64 SHA update, the
binary writer return and the serialization callback return.
The full body and the actual method word have now reached the
receiver at the saved RSP+88 slot. At +165 the driver sees a
nil error. Finishing this stream and hashing its result again
gives the independent legacy digest. This is a mathematical
equality before either remaining hash call executes. The original
key-hash image supplies the one-shot SHA-256 entry through the
same allocation, receive and writer frames.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyMessageX86`.

[Spend.KeyHashFixture.xLegacyTagWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagWriterX86.lean)
executes the four-byte store in the measured
little-endian encoder. Both checked returns use the saved caller
links. The SHA method at slot +24 receives the complete uint32
method in the allocated 4/4 slice. At the +215 call the receiver
still holds the actual encoded transaction. The subsequent
binary writer epilogue is checked separately.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagWriterX86`.

[Spend.KeyHashFixture.xLegacyTagMethod_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagMethodX86.lean)
checks the call into the fast encoder and its two
groups of argument saves. The actual descriptor hash selects
cell 91 in the second table. Its target at +1145 checks the
descriptor before loading the uint32 word at the callback's
saved address. R8 receives the method from the original interface
at +32. The +1187 continuation, receiver, 4/4 slice, full
signing value and previous SHA state agree at entry to PutUint32.
The method's receiver and length tests are checked separately.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagMethodX86`.

[Spend.KeyHashFixture.xLegacyTagBuffer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagBufferX86.lean)
follows the actual uint32 hash through the shift, mask
and loaded size table entry. Cell 91 reaches the +588 descriptor check
and the size helper returns four and a nil slice to +85. The caller
requests exactly four bytes with the loaded byte descriptor. For each
private allocator stack the scoped response clears those bytes and
resumes at +124. The callback links, writer arguments, full method and
the transaction stream survive. Method encoding and its later SHA
write remain separate.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagBufferX86`.

[Spend.KeyHashFixture.xLegacyTagCall_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagCallX86.lean)
follows the actual nil callback arm through the uint32
argument copy. The two interface pairs and the uint32 type and
pointer reach BinaryWrite with a +118 link. Four bytes at that
pointer agree with the independent codec. The little-endian table
has the measured PutUint32 entry. The callback's successful
epilogue is separately checked. No method bytes have entered
the hash at this call boundary.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagCallX86`.

[Spend.KeyHashFixture.xLegacyReleased_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyReleasedX86.lean)
uses the non-growing private channel service at the
reached send. Each choice of lower stack bytes admits the same
successful submission, after which the two actual returns restore
the callback, both nil errors and the writer holding the full body.
The signing method is still in its original four-byte slot.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyReleasedX86`.

[Spend.KeyHashFixture.xLegacyDefer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyDeferX86.lean)
checks the closure pointer and R11 call after the body
return. The reached closure loads the initialized handle and all
three slice words, then calls the linked send routine with +55
on the stack. The same stream contains the full edited body.
The two checked epilogues are separate claims at this point.
The original linked allocator and byte descriptor survive for the
later method suffix.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyDeferX86`.

[Spend.KeyHashFixture.xLegacyBodyWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBodyWrittenX86.lean)
checks the x86-64 no-witness branch and the lock time read
from the retained working header at offset 56. The measured SHA
call consumes its four bytes with link +771. The actual body
return reaches TxEncode +319 with both errors nil. The stream
matches the entire edited transaction codec. The same original
entry supplies the pool handle and the active release. The
upper frame retains the paired writer arguments, both driver
links, the saved digest pointer and the result allocation. This
precedes the deferred send, method suffix and final digest.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyWrittenX86`.

[Spend.KeyHashFixture.xLegacyOutputsWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputsWrittenX86.lean)
checks each x86-64 output in order. Each amount, script length
and payload has an independent private SHA stack. The source is
the measured original script or a blanked empty slice. Checked
returns through +183 and +679 resume the actual next comparison.
Equality reaches +690 with the version and both complete counted
vectors in SHA, including when the output count is zero. The
witness check and lock time follow this exit.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsWrittenX86`.

[Spend.KeyHashFixture.xLegacyOutputLength_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputLengthX86.lean)
recovers the three script words from the same active x86-64
output after its amount write. The call saves the +183 return
and sends the measured script length to the CompactSize writer.
That writer returns with a nil error at +61 and appends the
encoded length to SHA. The empty output case retains its +690
exit. A separate lemma checks the output epilogue at +183.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputLengthX86`.

[Spend.KeyHashFixture.xLegacyOutputAmount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputAmountX86.lean)
follows the x86-64 output call from the measured row through
the SHA response at +109. The amount contributes all eight
little-endian bytes under every private stack choice. An empty
output count reaches the prior +690 exit. The script and any
remaining records still need serialization.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputAmountX86`.

[Spend.KeyHashFixture.xLegacyOutputWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputWriterX86.lean)
checks the x86-64 output count before any table read. At
equality the empty vector goes directly to +690. Otherwise the
active record supplies its amount and script, with the earlier
writer and the measured +679 link. A separate lemma checks the
successful back edge with the restored index, count and table.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputWriterX86`.

[Spend.KeyHashFixture.xLegacyOutputCount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputCountX86.lean)
loads the edited output length from offset 40 and uses the
original writer and scratch slice. The measured count call returns
at +539 with a nil error pair. The SHA prefix includes every input
and the CompactSize output count, including zero. Separate readback
lemmas recover the amount and script of any active output.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputCountX86`.

[Spend.KeyHashFixture.xLegacyInputsWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputsWrittenX86.lean)
iterates over every effective input on x86-64. Each row sends
five fields using independent private stacks. The checked back
edge reloads the cursor, table and count after each successful
return. At equality the encoder reaches +483 with the version
and complete counted input encoding in SHA. The output count is
the next field.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsWrittenX86`.

[Spend.KeyHashFixture.xLegacyInputWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputWrittenX86.lean)
appends the first effective input to the version and count.
Five independent SHA replies consume the actual transaction ID, index,
script length, script bytes and sequence. A nil slice contributes no
bytes. A shortened script still uses the measured capacity. The checked
return reaches the body at +472 with both error words nil. A separate
back-edge lemma restores the next cursor.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWrittenX86`.

[Spend.KeyHashFixture.xLegacyScriptLength_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScriptLengthX86.lean)
continues at the actual x86-64 outpoint return and reads all three
script words from the effective row. The variable writer saves its
+135 caller and sends the measured length with the original buffer.
Its count returns to +61 with two nil error words. SHA now holds the
outpoint followed by that length. Separate checked blocks cover the
later payload call and its +106 return under supplied caller states.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptLengthX86`.

[Spend.KeyHashFixture.xLegacyOutpoint_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutpointX86.lean)
returns to the x86-64 input writer at +69 with both error words nil.
The effective row supplies the 32-byte previous transaction ID and
the little-endian index at offset 32. The second writer call returns
to +118 under its own private SHA stack choice. The same four-byte
writer proof also covers the separate +190 sequence site given its
own caller state. The first script and sequence still remain to send.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutpointX86`.

[Spend.KeyHashFixture.xLegacyInputHash_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputHashX86.lean)
appends the first previous transaction ID to the x86-64
version and count stream. The +69 outpoint call and +66 SHA Write
use the measured input row. The same grants bound the 32-byte
read. Every private SHA stack preserves the saved BP and links.
The next outpoint field is the index.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputHashX86`.

[Spend.KeyHashFixture.xLegacyInputWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputWriterX86.lean)
follows the count return through the signed cursor test and
measured table read. The linked x86-64 input helper receives the
effective record, version, writer and scratch slice with a +472 link.
The record is the selected original row for ANYONECANPAY. Separate
lemmas cover the next comparison after a successful input and the
exhausted branch at +483. This result ends at helper entry.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWriterX86`.

[Spend.KeyHashFixture.xLegacyCountWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCountWrittenX86.lean)
follows the x86-64 count call to the actual +325 continuation.
The prior SHA state contains the version. The next Write uses the
CompactSize encoding of the modified input length, including one
for ANYONECANPAY. Any admitted private stack gives the same stream
prefix and preserves the active closure, saved arguments, edited
transaction and copied arrays. Input fields follow this count.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCountWrittenX86`.

[X86.Execute.compactDispatch](../../BtcLean/Impl/ISA/X86/ExecuteCompactDispatch.lean)
follows the x86-64 count writer from its guard through the
selected one, three or five byte store and interface call. The
separate `compactArgument` proof identifies every stored count
with CompactSize. The epilogues resume at +74, +142 or +210 and
restore BP, both error words and the actual caller link. These
blocks require the stated slice, guard and table facts. The
caller supplies the SHA response separately.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteCompactDispatch`.

[SerializerOutputs.bound](../../BtcLean/Impl/ISA/Spend/SerializerOutputs.lean)
gives the byte and length equations for the output loop on both targets.
The output count precedes all output records, including blanked rows.
Each step adds exactly one amount and its counted script. The aggregate
script bound stays within the original one MiB, and the version, effective
inputs and every output prefix together fit sixteen MiB. The lock time
completes the independent transaction encoding.
Replay with `lake build BtcLean.Impl.ISA.Spend.SerializerOutputs`.

[SerializerInputs.bound](../../BtcLean/Impl/ISA/Spend/SerializerInputs.lean)
proves a four MiB bound for every prefix through the effective
inputs. Each record contributes a hash, index, counted script
of at most 25 bytes and sequence number. The complete prefix,
counted outputs and lock time encode the independent body.
These are codec identities and bounds for both targets.
Replay with `lake build BtcLean.Impl.ISA.Spend.SerializerInputs`.

[LegacyHashExample.invalidSingle_publicX86](../../BtcLean/Impl/ISA/Spend/LegacyInvalidPublicX86.lean)
uses the same key commitment, method and missing output as
the signed example. The key and DER prefix both parse. The
ECDSA equation fails and the actual nil item reaches a public
RET with error ten and zero remaining stack depth. The witness
chooses zero private scratch after the universal execution.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyInvalidPublicX86`.

[KeyHashFixture.xLegacyExecute_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyExecuteX86.lean)
covers matching key hashes, two successful parses and a missing SINGLE
output with Script flags clear. The push bounds supply both measured
operand lengths. The scoped ECDSA service computes the independent
equation on the three actual byte strings. After the checked returns,
false pushes nil directly and true writes one in a fresh object.
The final pop and public RET expose error ten or a nil interface at
depth zero. `XLegacyExecute.witness` chooses zeroed private scratch
and keeps the digest, actual checker arguments and reached caller.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicX86`.

[LegacyHashExample.signedSingle_publicX86](../../BtcLean/Impl/ISA/Spend/LegacySignedPublicX86.lean)
follows the checked conversion, true pop and nil returns to
the original caller with depth zero and byte one. The
`signedSingle_executeX86` theorem allows all earlier private
stack choices. Its public witness chooses zeroed scratch and
retains the reached digest, checker arguments, scoped ECDSA
response and caller registers.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedPublicX86`.

[LegacyHashExample.signedSingle_placed](../../BtcLean/Impl/ISA/Spend/LegacySignedPlacedX86.lean)
stores one in the fresh object and publishes its slice at depth one.
The original constructor fields and the active byte survive CHECKSIG
and both enclosing returns to Step at +331. The earlier rejected
parser still uses the same stack update with the nil slice.
The public condition check follows separately.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedPlacedX86`.

[LegacyHashExample.signedSingle_handler](../../BtcLean/Impl/ISA/Spend/LegacySignedHandlerX86.lean)
checks the preserved FS base and caller fields through the search,
cache test and checker returns. Both nonzero tests select the
linked one-byte allocator. The array type, link and guard precede
a separate private stack choice and a fresh zeroed byte. The +2493
store is checked separately before the stack update.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedHandlerX86`.

[LegacyHashExample.signedSingle_verdict](../../BtcLean/Impl/ISA/Spend/LegacySignedVerdictX86.lean)
uses the measured ECDSA routine as a primitive with a successful
no-growth reply. It verifies the actual slices, saves seven words
and allows arbitrary private stack below the link. Each such reply
has a witness. Four linked returns restore their callers and deliver
one in AX at CHECKSIG +2331. This result precedes the stack push.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedVerdictX86`.

[LegacyHashExample.signedSingle_crypto](../../BtcLean/Impl/ISA/Spend/LegacySignedCryptoX86.lean)
follows the two checked nil-cache and record-tag branches.
All nine incoming argument words follow the selected slices.
Their lengths fit the measured capacities and the same bytes
yield the independent true verdict at ECDSAVerify. The primitive
response and checker returns remain separate obligations.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedCryptoX86`.

[LegacyHashExample.signedSingle_x86](../../BtcLean/Impl/ISA/Spend/LegacySignedDispatchX86.lean)
reads the public key, DER prefix and digest one through the
second argument at the checked x86-64 signature checker entry.
For the signed third input the pure ECDSA rule on those bytes
agrees with Script and yields true. The claim stops at checker
entry. It does not cover the callee or the public Execute return.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedDispatchX86`.

[Spend.KeyHashFixture.xLegacyDispatch_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyDispatchX86.lean)
tracks the key, both DER copies and returned digest in the local
record. The original engine supplies a nil signature cache.
The shared continuation uses the restored caller and reads the same
digest slice throughout. The missing-output case specializes it to
the actual exceptional digest. The +269 link and both mapped
verifier methods are present at
the call. This claim stops before the signature check.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyDispatchX86`.

[Spend.KeyHashFixture.xLegacyInputCount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputCountX86.lean)
After the version write, the x86-64 body tests the nil error and
the saved base encoding, records a zero local byte and skips the
optional witness marker. It passes the length in the edited input
header to WriteVarIntBuf. This agrees with the signed vector even
when ANYONECANPAY selects one record. The +325 link, writer pair,
scratch slice and version prefix survive at entry. The result
stops before the helper encodes that count.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputCountX86`.

[Spend.KeyHashFixture.xLegacyVersionWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyVersionWrittenX86.lean)
The SHA Write model accepts the first x86-64 dispatch under the
checked pointer, method, link, slice, guard and memory permissions.
It consumes the reached receiver and source, saves three arguments
and spills capacity only for a nonempty pending block. Its chosen
representation preserves unused block bytes. Every private stack
choice yields the +139 continuation with a full count and nil error.
The source stays intact. Both digest counters are four. Finalizing
that stream gives the hash of the version prefix. The linked SHA
implementation and the remaining transaction writes are outside
this result.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionWrittenX86`.

[Spend.KeyHashFixture.xLegacyVersion_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyVersionX86.lean)
The x86-64 body prologue saves the writer pair and checks the
scratch capacity before copying the version. The first indirect
call reads the method slot of that same table and reaches SHA
Write with a +139 link. The actual source and length give exactly
the four version bytes in wire order. The receiver, both stack
frames and the armed release remain intact. This claim ends at
method entry, before the hash state consumes those bytes.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionX86`.

[Spend.KeyHashFixture.xLegacyBody_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBodyX86.lean)
The x86-64 encoder installs the allocated slice and arms a deferred
release on the channel it reads from the initialized global. Both
slice headers contain the same pointer and 8/8 bounds. The body call
pushes the +319 link and passes the working transaction, SHA writer,
protocol zero, base encoding one and all three slice words. At that
entry the receiver and the four-byte method at RSP+224 reconstruct
the independent legacy preimage and its digest. Serialization and
the writes to the hash state remain separate obligations.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyX86`.

[Spend.KeyHashFixture.xLegacyScratch_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScratchX86.lean)
The x86-64 receive service models an empty private channel. Its reply
forces the checked branch to request eight bytes from makeslice. The
allocator service checks the actual byte type, length, capacity and
link. It returns a zeroed buffer at +159. Both private stack areas
may vary independently. All five saved arguments, the signing method
and the original link survive. No data has been serialized at this point.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScratchX86`.

[Spend.KeyHashFixture.xLegacyReceive_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyReceiveX86.lean)
The checked x86-64 prologue preserves the transaction, method and writer
and reads the initialized channel. The reached receive has its +120
continuation and an empty 24-byte destination. The empty-channel relation
applies to that memory. This claim stops before the runtime response.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyReceiveX86`.

[Spend.KeyHashFixture.xLegacyPool_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPoolX86.lean)
The x86-64 fixture loads three linked routines and two read-only records.
The startup word models a channel already initialized by Go. This nonzero
handle remains in memory with the writer, empty digest and measured
transaction when the caller reaches BtcEncode. This proof stops before
the first receive and assumes the initialized value.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPoolX86`.

[Spend.KeyHashFixture.xLegacyEncoder_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyEncoderX86.lean)
The x86-64 callback saves both writer words, loads the edited
transaction and hash type through DX and pushes the +60 return
address. At BtcEncode, AX supplies the transaction and BX and CX
supply the initialized writer. DI and SI select protocol version
zero and base encoding. Applying the Lean codec to this receiver
and the saved four-byte method gives the signing preimage. The
proof stops at encoder entry, before the first byte is written.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyEncoderX86`.

[X86.EngineWitness.KeyHash.dispatch](../../BtcLean/Impl/ISA/X86/EngineWitnessHashCall.lean)
continues the P2PKH caller from the Step after OP_DUP. The
[checked read and dispatch](../../BtcLean/Impl/ISA/X86/ExecuteHashStep.lean)
charge the second operation and follow slot 169 to the branch at
dispatchOpcode +2411. The CALL saves +2437 and enters the linked
opcodeHash160 with the original receiver, opcode record and nil
data slice. The signature and both key headers still reference
their original bytes. This stops before the callee's first fetch.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessHashCall`.

[X86.EngineWitness.KeyHash.selected](../../BtcLean/Impl/ISA/X86/EngineWitnessKeyHash.lean)
loads two complete unlocking pushes and the corresponding spent
output's P2PKH script into the indexed caller with zero flags.
The [loader](../../BtcLean/Impl/ISA/X86/EngineWitnessDupLayout.lean)
installs the same helper text for any 20-byte hash. The four
constructor allocation replies and the DropN conversion use the
existing service. After OP_DUP the next Step sees OP_HASH160 at
`0x9001`. The opcode index and operation count are one. The first
item remains below two references to the second payload.
This prefix does not check the hash or validate either payload.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessKeyHash`.

[X86.EngineWitness.Dup.agrees](../../BtcLean/Impl/ISA/X86/EngineWitnessDup.lean)
supplies a [caller](../../BtcLean/Impl/ISA/X86/EngineWitnessDupMemory.lean)
for the [complete return](../../BtcLean/Impl/ISA/X86/ExecuteDupSpend.lean).
The selected input pushes 1 to 520 bytes and the spent script is
exactly OP_DUP. With zero machine flags, the constructor and Execute
use the existing four allocation replies, both alternate-stack error
conversions and a final conversion only on a false top. PopBool
scans the original bytes and leaves depth one. The specification
requires witness checking off or an empty selected witness. The
input array holds at most 2²¹ entries.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessDup`.

[X86.Execute.returns_pushSequence](../../BtcLean/Impl/ISA/X86/ExecutePushSpend.lean)
binds the linked constructor and Execute to the independent Script
verdict. With WITNESS off and an empty unlocking script, the final
pop selects the last item, checks its bytes for zero or negative
zero and leaves one fewer item. A false top returns ErrEvalFalse.
The proof assumes the represented engine layout and the explicit
allocation and error conversion contracts.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushSpend`.

[X86.Execute.returns_payload](../../BtcLean/Impl/ISA/X86/ExecutePayloadSpend.lean)
follows the constructor and Execute for an empty scriptSig and one
direct or prefixed push of one to 520 bytes. The checked PopBool
reads the original script slice. The ignored DropN conversion is
required on both paths and a second conversion only on rejection.
The machine disables CLEANSTACK, SIGPUSHONLY, MINIMALDATA and
WITNESS. The selected input must have no witness if the specification
checks it. Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePayloadSpend`.

[X86.Execute.PushResult.condition](../../BtcLean/Impl/ISA/X86/ExecutePushCondition.lean)
follows the last push of the locking script through the depth
check, DropN on the empty alternate stack, Step return and call
to CheckErrorCondition. The conversion contract preserves
the top slot and the script bytes. The loop also carries the engine
flags and script selection through the intervening dispatches.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushCondition`.

[X86.Execute.executePushSequenceFramed](../../BtcLean/Impl/ISA/X86/ExecuteUnlockLoop.lean)
checks the complete first sequence up to the last dispatch return.
The same induction now carries an invariant across each Step call.
Reads outside the caller frame, stack array, opcode index, tokenizer
and stack depth keep their original values. This lets the caller
recover the locking header when it finishes scriptSig.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteUnlockLoop`.

[The x86-64 script switch](../../BtcLean/Impl/ISA/X86/ExecuteSwitchPreserved.lean)
preserves reads in the original engine and script pair outside six
mutable fields or ranges. The actual switch resets the code separator.
[The next DUP](../../BtcLean/Impl/ISA/X86/ExecuteSwitchPair.lean)
retains reads disjoint from its call frames, stack array and affected
engine fields. The proof includes both checked Step calls and the
modeled DropN conversion. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecuteSwitchPair`.

[X86.Execute.executeSwitchSequence](../../BtcLean/Impl/ISA/X86/ExecuteSwitchSequence.lean)
starts from a returned engine with 1 to 1,000 nonempty scriptSig
pushes and a nonempty parsed locking script. The DropN conversion
must preserve the script headers, tokenizer pointer and occupied
main-stack slots. The next Step starts the locking script with
fresh counters and every payload still backed by scriptSig.
[OP_DUP](../../BtcLean/Impl/ISA/X86/ExecuteSwitchDup.lean)
charges one operation and duplicates the last header. At depth
1,001 the stack test remains pending.
[With two pushes](../../BtcLean/Impl/ISA/X86/ExecuteSwitchPair.lean)
and a nonempty suffix, the depth check passes and Step reenters at
byte one with the original lower item and two references to the top.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSwitchPair`.

[X86.Execute.executePushSequence](../../BtcLean/Impl/ISA/X86/ExecutePushSequence.lean)
starts Execute with a returned engine. The first selected script
can be the unlocking or the locking script. It must contain one
to 1,000 nonempty pushes within 10,000 bytes. The loop checks
the intermediate Step returns and protects all earlier stack
items. The last push leaves the cursor at the end of the script
and the operation count unchanged. The proof stops before the
final stack limit test at Step offset 331.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushSequence`.

[X86.Execute.FirstPush.secondPush](../../BtcLean/Impl/ISA/X86/ExecuteSecondPush.lean)
checks two pushes on the first script selected by the constructor.
After the first push, Step checks the stack limit and returns
with another token to read. Execute calls Step again with the
saved cursor. The second push preserves the first stack slot and
the script bytes it references. The proof ends at Step offset
331 before the next depth check, allowing a remaining suffix.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSecondPush`.

[X86.Execute.newEngineFirstPush](../../BtcLean/Impl/ISA/X86/ExecutePushEntry.lean)
starts before NewEngine parses either script. With WITNESS off
and P2SH disabled or the template absent, the constructor makes
four allocation requests. Execute reads a direct or prefixed push
from the first nonempty script. The proof keeps the saved caller
slots and follows both opcode returns to Step at offset 331.
The entire allocated main stack must lie outside the execution
frame. The depth check and spend verdict come later.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePushEntry`.

The [Core RIPEMD-160 service](../../BtcLean/Impl/ISA/Core/RipemdFinalize.lean)
specializes the two methods to HASH160. A new 96-byte receiver
holds the five initial words and a zero count at offset 88.
[Write](../../BtcLean/Impl/ISA/Core/RipemdWrite.lean) copies
32 bytes into the buffer at offset 20. Finalize takes them back
out using the count, pads a single block and writes the result.
The caller must show the received IV, the input length and the
separation of the receiver and destination. These are method
contracts. Replay the proofs about their effects with
`lake build BtcLean.Impl.ISA.Core.RipemdFinalize`.

The shared [Core memcmp contract](../../BtcLean/Impl/ISA/Core/Memcmp.lean)
reads both operands from the incoming memory. The signed low 32 bits
have the sign of the first unsigned byte difference or are zero for
equal operands. The architecture-specific caller must justify the
linked import, permissions, return registers and scratch.
Replay with `lake build BtcLean.Impl.ISA.Core.Memcmp`.

The [Core SHA-256 receiver](../../BtcLean/Impl/ISA/Core/ShaState.lean)
starts with eight 32-bit words in little-endian order and a zero
64-bit byte count at offset 96. The unused block needs no initial
value. Replay with `lake build BtcLean.Impl.ISA.Core.ShaState`.

[DigestEqual](../../BtcLean/Impl/ISA/DigestEqual.lean) relates
the two live byte ranges to the expected HASH160 comparison.
The opcode still has to read those ranges and act on the result.
Replay with `lake build BtcLean.Impl.ISA.DigestEqual`.

[RipemdState](../../BtcLean/Impl/ISA/RipemdState.lean) describes
the 104-byte Go digest with the five initial chaining words and
two byte counts at offsets 88 and 96. [RipemdReply](../../BtcLean/Impl/ISA/RipemdReply.lean)
models a single 32-byte Write followed by Sum into an empty slice
with room for 20 bytes. Write populates offsets 20 through 51 from
the incoming slice. Sum computes [Lean RIPEMD-160](../../BtcLean/Crypto/Ripemd160.lean)
from those bytes and the pending count. The contracts need no initial
values for unused buffer bytes or padding. Each caller must establish
the reached entries, arguments and permissions. The implementation of
each linked primitive remains outside these contracts.
Replay with `lake build BtcLean.Impl.ISA.RipemdReply`.

[ShaReply](../../BtcLean/Impl/ISA/ShaReply.lean) models a SHA-256
primitive's effect. Its arguments are the incoming memory, data
pointer, length and destination. The input is read before any writes.
The result matches [Lean SHA-256](../../BtcLean/Crypto/Sha256.lean)
byte for byte and every disjoint read is unchanged. This contract
leaves the calling convention, permissions and reached entry to each
machine proof. It does not establish correctness of a linked SHA-256
implementation.
Replay with `lake build BtcLean.Impl.ISA.ShaReply`.

[The legacy version](../../BtcLean/Impl/ISA/Core/LegacyVersion.lean)
occupies the first four bytes of every legacy signing preimage.
The header proof identifies that slice after a copy to caller memory.
[Core.Sha.extend](../../BtcLean/Impl/ISA/Core/ShaExtend.lean) reads
the existing receiver and the argument from memory. The first write
agrees with `Core.Sha.write`. Further writes use only the active
[pending bytes](../../BtcLean/Impl/ISA/Core/ShaAppend.lean) and the
existing chaining state. The accumulated count must fit in 64 bits.
The contract preserves disjoint reads and leaves call-site decoding
and argument selection to the caller.
Replay with `lake build BtcLean.Impl.ISA.Core.LegacyVersion BtcLean.Impl.ISA.Core.ShaExtend`.

[Core.Sha.write](../../BtcLean/Impl/ISA/Core/ShaWrite.lean) models
one Write on an initialized 104-byte Core receiver. It reads
the input slice, compresses each full block and stores the
remaining bytes at offset 32 and the total count at offset 96.
[Core.Sha.finalize](../../BtcLean/Impl/ISA/Core/ShaFinalize.lean)
uses the receiver's chaining words, count and pending bytes.
[The split-block proof](../../BtcLean/Impl/ISA/Core/ShaBlocks.lean)
connects the two compression stages to Lean SHA-256. Every byte
of the 32-byte output agrees with the digest of the original
input. Disjoint reads survive both services. The callers must check
the ABI, memory permissions, scratch and actual entry points.
The linked method bodies remain outside this model.
Replay with `lake build BtcLean.Impl.ISA.Core.ShaFinalize`.

[DigestInfo](../../BtcLean/Impl/ISA/Digest.lean) reads the allocation
descriptors used by the hash handler on each btcd pin. The
[array images](../../BtcLean/Impl/ISA/StackImages.lean)
and [byte images](../../BtcLean/Impl/ISA/SpendImages.lean)
come from file-backed `.rodata`. The 72-byte array descriptor
names the matching byte descriptor at offset 48 and records 20
elements at offset 64. Both proofs check the size, pointer prefix,
alignment and kind on both types.
Replay with `lake build BtcLean.Impl.ISA.Digest`.

[Spend.keyParses_of_bad_shape](../../BtcLean/Impl/ISA/Spend/KeyShape.lean)
relates the first tag and the total length of the vector to the independent
SEC1 parser. Tags 2 and 3 require 33 bytes. Tags 4, 6 and 7 require 65.
Every other tag fails on a nonempty vector. A matching size still leaves
the actual point and any hybrid parity check to the parser.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyShape`.

[Spend.keyHashPatternAt](../../BtcLean/Impl/ISA/Spend/LegacyMatch.lean)
relates the length test and pointwise equality at a candidate address
to the independent Script prefix comparison. Given the program and
encoded signature bytes in memory, the five opcode starts and the end
cursor can match only at offset two, exactly when the full signature
equals the hash. Each target must still prove its loop and byte reads.

[LegacyBuffer](../../BtcLean/Impl/ISA/LegacyBuffer.lean) models
two Go memory effects. A fresh byte slice starts with its capacity
cleared. A move copies the requested number of bytes from the incoming
memory, including for overlapping ranges. The proofs preserve all
disjoint reads and establish the bytes of a move after a prefix.
Each caller must supply the actual request, permissions, available
capacity, address, scratch space and return convention.

[VerifyMessage](../../BtcLean/Impl/ISA/VerifyMessage.lean) models
the concatenation of strings from the incoming Go memory. It proves
the exact output and retention of disjoint reads. The two linked
OP_EQUALVERIFY names and their failure suffixes both yield the 21
bytes of `OP_EQUALVERIFY failed`. This covers the string service's
data effect. The caller must still supply the actual arguments.

Replay with `lake build BtcLean.Impl.ISA.VerifyMessage`.

[ScriptErrorInfo](../../BtcLean/Impl/ISA/ScriptErrorInfo.lean) reads
the type descriptors and error tables on both btcd targets. The element
of the pointer passed to `errors.As` is the same 24-byte type as the
script-error conversion uses. The parse error implements the same
interface with a different concrete type. This checks the type data.
It does not execute reflection or determine the call result.

Replay with `lake build BtcLean.Impl.ISA.ScriptErrorInfo`.

[SingleInfo](../../BtcLean/Impl/ISA/SingleInfo.lean) checks the type
used by btcd for legacy SINGLE without a matching output. Both
mapped arrays have 32 one-byte elements and no pointers. The
descriptor at offset 48 of each array names the same executable's
byte type. This establishes the allocation layout. The caller
must still establish the requested type and resulting bytes.
Replay with `lake build BtcLean.Impl.ISA.SingleInfo`.

[TrueInfo](../../BtcLean/Impl/ISA/TrueInfo.lean) checks the distinct
`[1]byte` type for equality's true result. The mapped array and
element descriptors give the size, alignment, pointer count and
element type on both architectures.

Replay with `lake build BtcLean.Impl.ISA.TrueInfo`.

[StackPush](../../BtcLean/Impl/ISA/StackPush.lean) models the
stores made by both btcd dispatchers when the stack has room.
The depth increases first, then the length, capacity and pointer
fill the next 24-byte slot. The proof protects all earlier slots
and reads outside the two written regions.

[ExecuteNext](../../BtcLean/Impl/ISA/X86/ExecuteNext.lean) uses the
checked tokenizer return for the first byte of a nonempty locking
script when the unlocking script is empty. The cursor advances to
one and the ordinal to zero. Step loads the opcode record and a nil
payload, then pushes its next return address in the old link slot.
[firstOpcode](../../BtcLean/Impl/ISA/X86/ExecuteOpcode.lean) reaches
executeOpcode from the public Execute entry. The byte at the record
in RBX is the original script byte. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecuteOpcode`.

[firstDispatch](../../BtcLean/Impl/ISA/X86/ExecuteDispatch.lean)
reaches the linked x86-64 dispatchOpcode entry for an initial
one-byte token no greater than OP_16 on the same constructor path.
[ExecuteChecks](../../BtcLean/Impl/ISA/X86/ExecuteChecks.lean)
checks the unsigned range test and both reads of the record byte.
[ExecuteContext](../../BtcLean/Impl/ISA/X86/ExecuteContext.lean)
derives the empty conditional stack, disabled minimal-data check
and nil Taproot context from the original engine. The dispatcher
receives the record and empty payload with a return address of
executeOpcode+624. Replay with
`lake build BtcLean.Impl.ISA.X86.ExecuteDispatch`.

[firstHandler](../../BtcLean/Impl/ISA/X86/ExecuteHandler.lean)
connects the same execution path to the [dispatcher jump](../../BtcLean/Impl/ISA/X86/ExecuteJump.lean).
The original live set protects the records and the distinct table
of absolute addresses. The five dispatcher spills preserve both
tables and the caller's links. The checked jump selects the address
indexed by the original first byte, leaving that byte in RDX.
OP_0 reaches offset 61 and OP_1 through OP_16 reach offset 463.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteHandler`.

[firstZero](../../BtcLean/Impl/ISA/X86/ExecuteZero.lean) follows the
x86-64 public Execute entry to Step+331 when the first byte is OP_0.
The first 24-byte stack item must be separate from the execution
stack. [ExecuteZeroPush](../../BtcLean/Impl/ISA/X86/ExecuteZeroPush.lean)
checks the inlined append without growth and the two returns.
[ExecuteZeroFrame](../../BtcLean/Impl/ISA/X86/ExecuteZeroFrame.lean)
uses the same push model as RV64. The main stack now contains a
single nil slice. The opcode succeeded and Step still has to check
the stack limit and script completion before the final verdict.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteZero`.

[repeatNext](../../BtcLean/Impl/ISA/X86/ExecuteRepeat.lean) proves
that a cursor short of the script end returns false and nil to
the execution loop. That means another Step is needed. With an
empty unlocking script and a width-one locking script of 2 to
10,000 bytes starting with OP_0, the
[second read](../../BtcLean/Impl/ISA/X86/ExecuteSecondToken.lean)
returns to Step at offset 165. The cursor is two, both opcode
indices are one and the nil slice remains on the stack.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteSecondToken`.

For OP_0 OP_NOP, [returns_zeroNop](../../BtcLean/Impl/ISA/X86/ExecuteNopSpend.lean)
follows that second token through the linked dispatcher. OP_NOP
counts as one operation and leaves the nil item in place. Step
discards error 28 from DropN(0). Execute consumes the false item
and returns error 10, agreeing with
[scriptCheck_zeroNop](../../BtcLean/Impl/ISA/Spend/ZeroNop.lean).
The four allocation replies and two error copies remain explicit.
Other second opcodes require their own dispatch proofs.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteNopSpend`.

[returns_zeroNops](../../BtcLean/Impl/ISA/X86/ExecuteNops.lean)
extends the same x86-64 rejection to one through 201 trailing
OP_NOPs. At 22 the locking script has the P2SH template length.
The constructor checks the leading OP_0 and rules out a match.
The [loop](../../BtcLean/Impl/ISA/X86/ExecuteNopLoop.lean) follows
each call to Next and the linked opcode handler. It preserves the
nil item while advancing the cursor and operation count. The last
Step takes the completion branch. The machine requires CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS off. The independent
[Script verdict](../../BtcLean/Impl/ISA/Spend/ZeroNops.lean)
holds for every choice of flags.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteNops`.

[dropAfterZero](../../BtcLean/Impl/ISA/X86/ExecuteDrop.lean)
specializes the x86-64 path to an empty unlocking script and
the one-byte locking script OP_0. The [saved engine fields](../../BtcLean/Impl/ISA/X86/ExecuteDropFields.lean)
give main depth one, alternate depth zero and cursor one at length
one. [Step](../../BtcLean/Impl/ISA/X86/ExecuteLimit.lean) checks the
stack limit, advances the opcode index, checks script completion
and calls DropN with count zero and a return address of Step+453.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteDrop`.

[zeroDropped](../../BtcLean/Impl/ISA/X86/ExecuteDropped.lean)
reaches Step+453 with error 28. The linked [DropN branch](../../BtcLean/Impl/ISA/X86/ExecuteDropBox.lean)
constructs the error and calls convT. The [conversion contract](../../BtcLean/Impl/ISA/X86/ExecuteDropRuntime.lean)
copies the three words, including the message pointer 0xad7d6f
and length 46. It preserves the saved BP and Step link and returns
to the link pushed by DropN. The method then returns the boxed
error to Step. The final Script verdict still depends on how Step
uses this result and how the loop checks the main stack.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteDropped`.

[zeroCondition](../../BtcLean/Impl/ISA/X86/ExecuteCondition.lean)
follows Execute through the conversion and the Step return to
CheckErrorCondition. [Step](../../BtcLean/Impl/ISA/X86/ExecuteFinish.lean)
ignores both result words from DropN and returns done and nil.
The proof reuses the RV64 model of the four engine updates. The
helper must preserve the [live slots](../../BtcLean/Impl/ISA/X86/ExecuteSaved.lean)
and the [engine and first item](../../BtcLean/Impl/ISA/X86/ExecutePostDrop.lean).
The final call receives the engine, a true final flag and a main
stack holding one nil slice. The verdict still requires the truth
test and the three returns to the caller.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteCondition`.

[zeroObserved](../../BtcLean/Impl/ISA/X86/ExecuteObserve.lean)
follows the linked x86-64 OP_0 path through the stack truth test.
At depth one the [final check](../../BtcLean/Impl/ISA/X86/ExecuteCheckEntry.lean)
continues with either clean stack bit. The constructor still requires
the bit off. The [calls](../../BtcLean/Impl/ISA/X86/ExecuteToPop.lean)
reach [nipN](../../BtcLean/Impl/ISA/X86/ExecuteNip.lean) at index zero.
It returns the actual nil slice and sets depth zero. [PopBool](../../BtcLean/Impl/ISA/X86/ExecutePop.lean)
returns false and nil without loading a payload byte. The next
instruction is CheckErrorCondition+314. The error construction
and three outer returns remain to be checked.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteObserve`.

[X86.Execute.returns_zero](../../BtcLean/Impl/ISA/X86/ExecuteZeroSpend.lean)
proves the selected input's rejection for an empty scriptSig and
a single OP_0. The constructor and Execute use the linked x86-64
fork images. The [false branch](../../BtcLean/Impl/ISA/X86/ExecuteFalse.lean)
constructs ErrEvalFalse with code 10, pointer 0xad607b and length
44. The [second conversion](../../BtcLean/Impl/ISA/X86/ExecuteFalseBox.lean)
copies these words. [Three checked returns](../../BtcLean/Impl/ISA/X86/ExecuteFalseReturn.lean)
deliver the nonzero error table and the copied value to the caller.
The result compares the actual returned table to zero. It restores
RSP, RBP, the goroutine, FS, XMM15 and protected reads outside the
constructor frame.

The machine requires sufficient stack, the write barrier off,
CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS off, and the
declared code, data, permissions and frame separation. The four
allocation contracts cover the engine, script headers and two
stack arrays. The two conversion calls copy error 28 and then
error 10. These contracts assume success without stack relocation.
The specification rejects regardless of witness or flags. The input
relation covers the fields used by this path. Coverage of arbitrary
transactions and general Script agreement remains open.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteZeroSpend`.

[X86.Execute.firstNumber](../../BtcLean/Impl/ISA/X86/ExecuteNumberStack.lean)
follows the linked x86-64 dispatcher for OP_1 through OP_16 to
PushInt. The additional 192 stack bytes hold both return links,
the saved base pointer, the receiver and the integer. Lean checks
the stack guard and the request to makeslice for a slice of bytes
with length zero and capacity nine. This theorem stops at the call.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteNumberStack`.

[X86.Execute.firstPushed](../../BtcLean/Impl/ISA/X86/ExecuteNumberResult.lean)
continues from the same public entry through the return from PushInt.
The [makeslice contract](../../BtcLean/Impl/ISA/X86/ExecuteNumberCall.lean)
supplies nine readable and writable bytes outside the protected
regions and the 192-byte PushInt frame. The first item slot is
protected. The contract allows overlap with unused stack capacity.
The helper pops the link and preserves RBP, the goroutine, FS,
XMM15 and the [live bytes](../../BtcLean/Impl/ISA/X86/ExecuteNumberLive.lean).
The initial contents of the returned buffer are arbitrary.

Lean checks the linked magnitude loop and sign tests. Each positive
constant needs one byte. The first stack append reuses the original
array, with the barrier off. The resulting depth, slice and payload
match the [same memory updates as RV64](../../BtcLean/Impl/ISA/RV64/ExecuteNumberReturn.lean).
The checked return restores the dispatcher frame at offset 485.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteNumberResult`.

[X86.Execute.positiveObserved](../../BtcLean/Impl/ISA/X86/ExecuteObservePositive.lean)
connects the public Execute invocation to the true result of PopBool
for OP_1 through OP_16. The dispatcher and opcode method restore the
Step frame. The alternate stack is empty, so DropN receives count
zero and boxes error 28. Step ignores that error. The conversion
must preserve the payload byte as well as the live caller slots.

The [condition call](../../BtcLean/Impl/ISA/X86/ExecutePositiveCondition.lean)
receives the original item. Removing the item reduces the main stack
depth to zero. [PopBool](../../BtcLean/Impl/ISA/X86/ExecutePopPositive.lean)
reads the byte from the returned slice, rules out zero and negative
zero, and returns one with a nil error to CheckErrorCondition.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteObservePositive`.

[X86.Execute.returns_positive](../../BtcLean/Impl/ISA/X86/ExecutePositiveSpend.lean)
connects NewEngine, Execute and the [three final returns](../../BtcLean/Impl/ISA/X86/ExecutePositiveReturn.lean)
to the selected input and spent script. CheckErrorCondition sees a true
Boolean and no pop error. Execute returns two nil words, restores the
stack and base pointers, goroutine, FS and XMM15 and preserves the
live reads outside the constructor frame. Its final RET is checked.

The five allocation responses cover the engine, the pair of scripts,
the two stack arrays and the number buffer. The one conversion copies
the ignored error 28. The proof requires a disabled write barrier,
enough stack, no stack relocation and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS off in the Go flags.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecutePositiveSpend`.

[returns_numberSuffix](../../BtcLean/Impl/ISA/X86/ExecuteNumberSuffix.lean)
allows zero through 201 OP_NOPs after OP_1 through OP_16. Each
iteration preserves the one-byte number and the stack entry that
points to it. The final PopBool reads that byte. Both error words
are nil. The machine assumptions stay the same. The independent
[Script theorem](../../BtcLean/Impl/ISA/Spend/NumberSuffix.lean)
requires witness checking off or an empty witness on the selected
input. At the P2SH template length the leading opcode rules out a
match. A second byte of OP_NOP cannot encode a witness length
between two and forty.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteNumberSuffix`.

[ExecuteOverLimit](../../BtcLean/Impl/ISA/X86/ExecuteOverLimit.lean)
and [ExecuteOverNumber](../../BtcLean/Impl/ISA/X86/ExecuteOverNumber.lean)
check rejection on the next OP_NOP after either kind of push. The
cursor advances to 203 and the count to 202 before the linked code
calls convT with error 15. The copied three-word error survives
the returns through executeOpcode, Step, Execute and the wrapper.
The stack still holds the original item. Neither case calls DropN.
Replay with `lake build BtcLean.Impl.ISA.X86.ExecuteOverNumber`.

### RV64 btcd on one-byte locking scripts

[RV64.NewEngine.selectInput](../../BtcLean/Impl/ISA/RV64/NewEngine.lean)
checks the input bounds, signature script header and argument spills
for any represented length. The empty and nonempty paths share that
proof. With either length nonzero, `requestEngine` reaches the linked
runtime address through the linker trampoline with a return link at
offset 226. `Request.size` identifies the 440-byte request from the
loaded type descriptor. The proof stops at the allocator entry.
Replay with `lake build BtcLean.Impl.ISA.RV64.NewEngine`.

At the return address, [clearEngine](../../BtcLean/Impl/ISA/RV64/EngineClear.lean)
checks six passes of eight stores and a tail of seven stores. It accepts
any initial contents in the 440-byte allocation. The resulting memory
equals a single zero store over that whole range. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineClear`.

[install](../../BtcLean/Impl/ISA/RV64/EngineFields.lean) reads the live
write barrier and follows the disabled path. It stores the low 32 flag
bits, signature cache pointer, sighash cache pointer and input amount
at engine offsets 0, 88, 96 and 416. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineFields`.

With CLEANSTACK and SIGPUSHONLY off, [requestPair](../../BtcLean/Impl/ISA/RV64/EnginePair.lean)
checks the next allocation request for either P2SH setting when the
locking script length differs from 23. The constructor saves the
engine pointer and reaches the linked runtime address with the array
type in X10. Its size word is 48. Replay with
`lake build BtcLean.Impl.ISA.RV64.EnginePair`.

[ObjectRuntime](../../BtcLean/Impl/ISA/RV64/EngineObject.lean) assumes
successful finite allocation at a reached, mapped and executable
`runtime.newobject` with the given type. The response resumes at X1
with SP, g and the chosen live bytes preserved. X10 points to fresh,
eight-byte-aligned, readable and writable storage outside the frame.
The link and frame bytes 72 through 295 are protected. Slots 8 through
71 remain available to the callee. The contract permits arbitrary
initial object contents. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineObject`.

[requestScripts](../../BtcLean/Impl/ISA/RV64/EngineSetup.lean) starts
at NewEngine with an in-range input and sufficient stack. Under the
flag and length restrictions above, with at least one nonempty script,
it reaches the mapped second allocation after exactly one successful
`newobject` response. The proof retains the caller's protected reads,
the initialized engine bytes and both original script headers. The
second allocation and parsing still follow. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineSetup`.

At the second return link, [installHeaders](../../BtcLean/Impl/ISA/RV64/EngineHeaders.lean)
checks the six array stores and the stack slot at offset 184. The
write barrier must still be off. The first three words reproduce the
selected scriptSig, the next three reproduce the scriptPubKey, and
the loop starts at index zero. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineHeaders`.

[EngineLive](../../BtcLean/Impl/ISA/RV64/EngineLive.lean) adds the
440 bytes of engine storage to the live set for the second response.
It checks that the array misses the engine and that its stores leave
the original arguments and return link intact. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineLive`.

[enterLoop](../../BtcLean/Impl/ISA/RV64/EngineLoop.lean) composes the
two typed calls in order. It reaches offset 894 with both headers,
the original engine and the saved return link. The only external
transitions are at the mapped allocator, using the same response
function. The constructor still needs to parse both scripts and
finish initialization. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineLoop`.

[enterParser](../../BtcLean/Impl/ISA/RV64/EngineParse.lean) reaches the
linked `checkScriptParses` address with version zero and the selected
input's unlocking script. The loop call proof covers either slice at
a length from 0 through 10000. It checks the two loop spills and the
link back to offset 930. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineParse`.

[firstNext](../../BtcLean/Impl/ISA/RV64/ParseEntry.lean) checks the
version-zero parser entry with sufficient stack. The parser reserves
224 bytes, saves its link and spills the data pointer at offset 240.
It initializes a temporary tokenizer at offset 24 and copies eleven
words to offset 112. The copy has cursor zero, ordinal minus one and
a nil error interface. Both saved links survive. The proof reaches
the linked `Next` address before executing it. Replay with
`lake build BtcLean.Impl.ISA.RV64.ParseEntry`.

[checked_stopped](../../BtcLean/Impl/ISA/RV64/NextAccess.lean) checks
all fetches, loads, stores and the return from `Next` when the receiver
has an error or a signed cursor at or beyond the signed length. Only the
saved link needs write permission. Replay with
`lake build BtcLean.Impl.ISA.RV64.NextAccess`.

[returns_empty](../../BtcLean/Impl/ISA/RV64/ParseEmpty.lean) executes
the version-zero parser on an empty slice with arbitrary pointer and
capacity. It checks the nested tokenizer return and the parser's own
RET with sufficient stack. The interface is nil and the caller's link
at offset 224 is intact. There is no runtime transition on this path.
Replay with `lake build BtcLean.Impl.ISA.RV64.ParseEmpty`.

[checked_one](../../BtcLean/Impl/ISA/RV64/NextOneAccess.lean) checks
the RV64 width-one path with the barrier off. It checks the load of
the live table pointer, the first-byte probe, the script byte and the
record's width field. The proof permits any in-range cursor in a script
shorter than 2³¹ bytes with a clear error. It checks the updated ordinal,
the cursor, the published opcode, the empty payload and the return.
Replay with `lake build BtcLean.Impl.ISA.RV64.NextOneAccess`.

[consume](../../BtcLean/Impl/ISA/RV64/ParseIteration.lean) follows a
successful call back into the parser and checks the branch to the next
call. The cursor advances by one. All reads outside the receiver and
the nested link word keep their original values. Replay with
`lake build BtcLean.Impl.ISA.RV64.ParseIteration`.

[returns_widthOne](../../BtcLean/Impl/ISA/RV64/ParseWidthOne.lean)
checks the full version-zero parser on any represented sequence of
width-one opcodes shorter than 2³¹ bytes. Each pass consumes a byte
and preserves the two-word nil error. Exhaustion returns through both
linked RETs. This assumes sufficient stack, a disabled barrier and
the live table and access conditions in `Readable`. The constructor
itself checks the 10000-byte limit before calling the parser.
`WidthOne.constant` covers OP_0 through OP_16. A successful parse
leaves the Script execution verdict open. Replay with
`lake build BtcLean.Impl.ISA.RV64.ParseWidthOne`.

[Spend.Parses](../../BtcLean/Impl/ISA/Spend/Parse.lean) requires the
sum of the token sizes from `Token.readAll` to equal the input length.
This excludes a malformed tail even when the preceding tokens parse.
[checked_of_read](../../BtcLean/Impl/ISA/RV64/NextSuccessAccess.lean)
checks the linked tokenizer for each successful `Token.read`, including
direct pushes, unaligned length fields and zero-length PUSHDATA pushes.
[returns_complete](../../BtcLean/Impl/ISA/RV64/ParseComplete.lean)
uses the shorter suffix to prove termination of `checkScriptParses`
on those scripts. It checks the nil error and the caller's memory at
return. The version is zero, the barrier is off and the stack and
tables satisfy `Readable` and the entry conditions above. Length is
below 2³¹ and at most the slice capacity, which is below 2⁶³.
Malformed-input rejection and execution require separate proofs.
Replay with `lake build BtcLean.Impl.ISA.RV64.ParseComplete`.

[Parse.returns_malformed](../../BtcLean/Impl/ISA/RV64/ParseRejected.lean)
follows the valid prefix of a malformed script to the first failed
`Token.read` under the same slice and barrier conditions. The
[linked tokenizer](../../BtcLean/Impl/ISA/RV64/NextFailureAccess.lean)
distinguishes a short direct push, a missing length field and a
short payload. It calls `concatstring4` for the message and `convT`
for the boxed error. The runtime contracts cover the reached calls,
the returned storage and preservation of live memory. The checked
instructions build error 27 and return the non-nil error interface
to the caller of `checkScriptParses`. Replay with
`lake build BtcLean.Impl.ISA.RV64.ParseRejected`.

[advanceParse](../../BtcLean/Impl/ISA/RV64/EngineAdvance.lean) reloads
the index and array cursor after a nil parser return. It advances the
cursor by 24 bytes and the index by one. At index two `exitParse`
reaches offset 1006 with the array pointer, count and unlocking script
length. Replay with `lake build BtcLean.Impl.ISA.RV64.EngineAdvance`.

[Parsing.step](../../BtcLean/Impl/ISA/RV64/EngineParsing.lean)
checks one complete loop iteration on a script made of width-one
opcodes with length at most 10000. Its inputs include the original
linked tables, script bytes and the stack guard. The parser sees
these values despite the earlier constructor stores and allocations.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineParsing`.

[parseScripts](../../BtcLean/Impl/ISA/RV64/EngineParsed.lean) connects
the two allocations, both size checks, both parser calls and the loop exit.
The allocator must keep the objects outside the nested stack slots. The
linked constructor has reached the store sequence for the script array.
The proof stops before the stores and does not assert a spend verdict.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineParsed`.

[assign](../../BtcLean/Impl/ISA/RV64/EngineAssign.lean) follows the
linked script stores with the write barrier off. Both branches start
from the index proved zero by the constructor's own stores. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineAssign`.

[EngineStackCall](../../BtcLean/Impl/ISA/RV64/EngineStackCall.lean)
checks the arguments and link register at each reached `runtime.makeslice`
entry. Each external response must provide fresh storage, preserve live
bytes and resume the caller. The caller proves both capacities. The first
request uses MINIMALDATA off. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineStackCall`.

[EngineStackStores](../../BtcLean/Impl/ISA/RV64/EngineStackStores.lean)
replays the two continuations after `makeslice`, including the barrier
tests. Both use the saved engine slot. With WITNESS off the linked branch
enters the script index check with the engine still in X5.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineStackStores`.

[EngineBytes](../../BtcLean/Impl/ISA/RV64/EngineBytes.lean) derives the
initial 440-byte engine model from the linked stores. Writing a stack
header updates the same bytes in the model and machine. An external
call must retain the engine, script array and live part of the frame.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineBytes`.

[EngineStackInit](../../BtcLean/Impl/ISA/RV64/EngineStackInit.lean)
composes the two requests with their continuations. The second allocation
protects the main stack as well as the engine and both script headers.
The proof carries the saved caller slots through both calls. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineStackInit`.

[initStacks](../../BtcLean/Impl/ISA/RV64/EngineStacks.lean) reaches
the script index check from constructor entry. Both scripts fit the
10,000-byte limit and have only width-one opcodes. At least one is
nonempty, the locking length differs from 23, and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA, WITNESS and the write barrier are off. The four runtime
responses allocate the engine, script array and two stacks. The theorem
stops before tokenizer initialization and the constructor return.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineStacks`.

[EngineSelect](../../BtcLean/Impl/ISA/RV64/EngineSelect.lean) checks the
array bounds test, header address and selected input. With the barrier
disabled the constructor clears eleven words and initializes the tokenizer
before copying the transaction. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineSelect`.

[EngineTokenizer](../../BtcLean/Impl/ISA/RV64/EngineTokenizer.lean)
connects the index test and both groups of stores to the same
`Scan.Fresh` predicate used for the scanner. The proof retains the script
array and caller slots for the transaction copy. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineTokenizer`.

[EngineTransaction](../../BtcLean/Impl/ISA/RV64/EngineTransaction.lean)
requires the original 64-byte transaction header to remain readable
and live. The checked stores use the caller's words, then reload the
original input index. The witness program pointer is still zero on
this path. Replay with `lake build BtcLean.Impl.ISA.RV64.EngineTransaction`.

[EngineSuccess](../../BtcLean/Impl/ISA/RV64/EngineSuccess.lean) reads
the nil witness program pointer, skips previous-output lookup, checks the
saved link and retires the decoded return. The engine and both headers
remain available after the return. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineSuccess`.

[returns_widthOne](../../BtcLean/Impl/ISA/RV64/EngineWidthOne.lean)
connects the entry, both parsers, four typed allocations, stores and
checked return. It retains the restrictions of `initStacks` and requires
a live transaction header and an even link. `Success.headers`,
`Success.input` and `Success.fresh` expose the returned machine state.
This result proves construction only. A valid engine can reject when
Execute runs. Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWidthOne`.

[NewEngine.returns_complete](../../BtcLean/Impl/ISA/RV64/EngineParseComplete.lean)
admits direct and prefixed pushes in either script. It checks both
parser calls on the original slice headers with their respective
capacity bounds, then uses the same four typed allocations and
constructor return. Each script must parse completely and have at
most 10,000 bytes. At least one is nonempty and the locking length
differs from 23. CLEANSTACK, SIGPUSHONLY, MINIMALDATA, WITNESS and the
write barrier are off. The proof ends at the constructor's return.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineParseComplete`.

[BuildWitness.run](../../BtcLean/Impl/ISA/RV64/BuildWitness.lean)
checks the linked RV64 witness recognizer for any represented
locking script outside the witness template. With the P2SH marker
clear and a witness present, the helper prepares error 63 and calls
convT through its trampoline. The contract must preserve both return
links. The proof checks the copied descriptor, including address
0x5aa906 and length 40. It makes no claim about the message bytes.
Replay with `lake build BtcLean.Impl.ISA.RV64.BuildWitness`.

[NewEngine.returns_unexpected](../../BtcLean/Impl/ISA/RV64/EngineUnexpected.lean)
starts at the RV64 constructor entry. Both scripts parse and
at least one is nonempty. WITNESS and BIP16 are on. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and the write barrier are off. When the
locking script matches neither template, a positive witness length
leads to a nil engine and boxed error 63 after four allocations.
The caller checks the same input again before passing both script
headers to the helper. The constructor returns before Execute.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineUnexpected`.

[NewEngine.returns_witnessAbsent](../../BtcLean/Impl/ISA/RV64/EngineWitnessAbsent.lean)
checks the RV64 constructor with WITNESS and BIP16 enabled,
a locking script outside both templates and no witness on the
selected input. The helper returns a nil error. Its frame keeps
the caller fields needed for tokenizer setup and the transaction
copy. The same four allocations suffice. The path audit excludes
the disabled check and the error conversion.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessAbsent`.

[RV64 IsPushOnlyScript](../../BtcLean/Impl/ISA/RV64/PushOnly.lean)
checks the call to Next and the return at offset 112. An opcode
above OP_16 stops the scan. At exhaustion the helper tests the nil
error field. The proof requires a complete parse, the initialized
tables, a disabled barrier and enough stack. It preserves the original
bytes and reads outside the 224-byte frame. A true push-only result
implies the parse assumption.
Replay with `lake build BtcLean.Impl.ISA.RV64.PushOnly`.

[returns_all](../../BtcLean/Impl/ISA/RV64/PushOnlyFailed.lean)
also covers arbitrary suffixes. The scanner stops at a non-push
without reading the tail. On a failed push, the live receiver
and cursor identify the failing byte. Next constructs the message
and boxes the error. A nonzero error interface leads to a false
return. The scanner preserves protected reads outside both frames
and the constructor's link at the incoming stack pointer.
Replay with `lake build BtcLean.Impl.ISA.RV64.PushOnlyFailed`.

The [matching constructor path](../../BtcLean/Impl/ISA/RV64/EnginePushPair.lean)
checks the call to the push-only helper with CLEANSTACK and
SIGPUSHONLY off. This uses 224 bytes of the parser reservation,
which must miss the first allocation. The constructor's own link
lies inside that range. [Scan.incomingLink](../../BtcLean/Impl/ISA/RV64/ScanEntry.lean)
and [PushOnly.returns_preserving](../../BtcLean/Impl/ISA/RV64/PushOnly.lean)
show that initialization and every iteration leave it alone.
On a push-only unlocking script of at most 10,000 bytes the helper
returns one to offset 582. The constructor sets the marker at
engine offset 82 and requests the script pair with return link 682.
Replay with `lake build BtcLean.Impl.ISA.RV64.EnginePushPair`.

[parseScriptsHash](../../BtcLean/Impl/ISA/RV64/EnginePushParsed.lean)
consumes the response to that request, writes both headers and
executes the two parser calls. The marker at offset 82 is still
one when the constructor reaches offset 1006. The parser and
scanner frames must miss both objects while they are live.
Replay with `lake build BtcLean.Impl.ISA.RV64.EnginePushParsed`.

[returns_hash](../../BtcLean/Impl/ISA/RV64/EnginePushComplete.lean)
follows the enabled match to the constructor return. With WITNESS
and MINIMALDATA also off, the constructor allocates both stacks,
selects the first nonempty script and copies the transaction and
input index. The engine still has the marker at byte 82. The
trace includes the two object and two stack responses. A nil
constructor error leaves the script verdict to Execute.
Replay with `lake build BtcLean.Impl.ISA.RV64.EnginePushComplete`.

With P2SH enabled and a matching output, [returns_notPushOnly](../../BtcLean/Impl/ISA/RV64/EnginePushRejected.lean)
follows the scanner back to NewEngine at offset 582 when the
unlocking script fails the push-only check. A malformed push
first takes the two tokenizer error calls. NewEngine copies
error 48 with a 35-byte message descriptor and returns a nil
engine before the script pair allocation. The proof checks the
descriptor and leaves the pointed-to bytes unspecified. With
CLEANSTACK, SIGPUSHONLY and the barrier off, this rejection
agrees with [scriptCheck_notPushOnly](../../BtcLean/Impl/ISA/Spend/PushOnlyFailure.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.EnginePushRejected`.

[NewEngine.hashPointer](../../BtcLean/Impl/ISA/RV64/EngineHash.lean)
checks the linked comparisons at byte offsets 0, 1 and 22. The
pointer selects the 20-byte payload exactly for a P2SH template.
Under the same parser, memory, allocation and flag restrictions,
`returns_unlessHash` also returns a fresh engine for length 23
when P2SH is off or the template fails. An enabled match still
requires a push-only check on the unlocking script.

For a malformed script, [the independent proof](../../BtcLean/Impl/ISA/Spend/ParseFailure.lean)
shows that a successful base evaluation consumes only complete tokens.
The selected spend therefore fails `scriptCheck` for any specification
flags and witness. The [linked RV64 constructor](../../BtcLean/Impl/ISA/RV64/EngineParseRejected.lean)
uses a narrower domain. CLEANSTACK, SIGPUSHONLY and the write barrier
are off, and the locking script length differs from 23. Both the input
and its spent coin are selected at the same valid index.

* `returns_malformed_sig` checks a malformed input script of at most
  10,000 bytes. Only the locking length is needed on this branch.
* `returns_malformed_pk` checks both scripts' bytes and capacities.
  The input parses completely and the locking script fails to parse.
  Both scripts have at most 10,000 bytes.

The runtime supplies the engine and script array, then constructs the
message and boxes the error. The checked return delivers a nil engine
and a non-nil error so the caller rejects before Execute. Replay with
`lake build BtcLean.Impl.ISA.RV64.EngineParseRejected`.

[ExecuteEntry](../../BtcLean/Impl/ISA/RV64/ExecuteEntry.lean)
models a caller invoking Execute with a fresh link on the engine returned
by NewEngine. The constructor model supplies the zero script version and
nil debug callback. The wrapper and loop check both stack guards before
the first Step call. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteEntry`.

[ExecuteStep](../../BtcLean/Impl/ISA/RV64/ExecuteStep.lean)
checks the stack guard and the signed bounds comparison in Step. The
script count and index follow from the constructor's stores. All three
links and both copies of the receiver survive to the tokenizer call.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteStep`.

[ExecuteFrame](../../BtcLean/Impl/ISA/RV64/ExecuteFrame.lean)
proves the new Step frame starts 96 bytes below the previous constructor
frame. The saved Next link occupies offset 24 of the earlier parser
frame. The parser's guard bound covers those entries. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteFrame`.

[ExecuteReadFirst](../../BtcLean/Impl/ISA/RV64/ExecuteReadFirst.lean)
starts Execute with a returned engine. The first nonempty script
may begin with any complete token. The proof stops at the linked
executeOpcode entry after checking Step, the Next return, receiver,
saved links and original live reads.
[ExecuteReadStep](../../BtcLean/Impl/ISA/RV64/ExecuteReadStep.lean)
also starts at a later Step entry. The byte cursor need not equal
the opcode index or operation count. The
[payload proof](../../BtcLean/Impl/ISA/RV64/ExecuteReadPayload.lean)
shows a nonempty operand has a nonzero pointer, sufficient capacity
and readable original bytes. A length-prefixed empty push at the
end of capacity keeps the pointer to its length field.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteReadFirst
BtcLean.Impl.ISA.RV64.ExecuteReadPayload`.

[RV64.Execute.ReadPath.push](../../BtcLean/Impl/ISA/RV64/ExecutePushPath.lean)
checks the RV64 call to executeOpcode for opcodes 1 through 78
and payloads of at most 520 bytes. The dispatcher writes the
new depth and all three slice fields, then both opcode calls
return nil to Step. The theorem tracks the byte cursor, ordinal
and operation count separately. It requires spare stack capacity,
a nil Taproot context, an empty conditional stack, MINIMALDATA off
and the write barrier off. Stack growth and the rest of Step
remain separate obligations.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushPath`.

With WITNESS and P2SH enabled, the RV64 btcd constructor checks
the selected witness length before the push. An empty witness
[continues to Execute](../../BtcLean/Impl/ISA/RV64/ExecutePayloadAbsent.lean).
A nonempty one [returns error 63](../../BtcLean/Impl/ISA/RV64/ExecutePayloadUnexpected.lean),
including when the payload would itself cast to false. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePayloadAbsent` and
`lake build BtcLean.Impl.ISA.RV64.ExecutePayloadUnexpected`.

[RV64.Execute.returns_pushSequenceAbsent](../../BtcLean/Impl/ISA/RV64/ExecutePushAbsent.lean)
and [the unexpected witness case](../../BtcLean/Impl/ISA/RV64/ExecutePushUnexpected.lean)
cover the same sequence with WITNESS and P2SH enabled. The selected
witness count determines whether the constructor returns the engine
or rejects the spend before Execute.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushAbsent BtcLean.Impl.ISA.RV64.ExecutePushUnexpected`.

[RV64.Execute.returns_pushLimitAbsent](../../BtcLean/Impl/ISA/RV64/ExecutePushLimitWitness.lean)
checks 1,001 complete nonempty pushes with WITNESS and P2SH on.
The empty selected witness reaches the depth error in Execute.
With a nonempty witness, `returns_pushLimitUnexpected` rejects in
NewEngine. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushLimitWitness`.

[RV64.Execute.returns_pushSequenceOverLimit](../../BtcLean/Impl/ISA/RV64/ExecutePushOverLimit.lean)
checks a locking script of exactly 1,001 complete nonempty data pushes
within 10,000 bytes. With WITNESS off the constructor succeeds and
Step rejects the first excess item with error 16 before advancing
the opcode index. The path includes one error conversion. It never
calls DropN or PopBool. The independent evaluator rejects at the same
item for any Script flags. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePushOverLimit`.

[RV64.Execute.executePairDupHolding](../../BtcLean/Impl/ISA/RV64/ExecuteSwitchPair.lean)
follows two unlocking pushes, the conversion inside DropN and the switch
to a nonempty locking script beginning with OP_DUP. It preserves the
transaction and both script headers through the next Step, provided the
156-byte DupN spill range misses the separate header pair. The code
separator remains at its reset value. The original entry points project
their earlier results without adding that condition to their inputs.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSwitchPair`.

[RV64.Execute.executeSwitchSequence](../../BtcLean/Impl/ISA/RV64/ExecuteSwitchSequence.lean)
starts on a returned engine with 1 to 1,000 nonempty scriptSig pushes.
Each payload has at most 520 bytes. The first DropN conversion must
preserve both script headers and all occupied main-stack slots. Step
then starts the nonempty locking script at byte zero with both the
opcode index and charged count reset. Its first
[OP_DUP](../../BtcLean/Impl/ISA/RV64/ExecuteSwitchDup.lean) copies the
last slice header and charges one operation. At depth 1,001 the limit
check remains pending. With [two unlocking items](../../BtcLean/Impl/ISA/RV64/ExecuteSwitchPair.lean)
and more locking bytes, the path reaches the next Step at depth three.
The first slot remains intact and the other two alias the second
unlocking payload. The remaining opcodes and verdict are outside this
claim. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSwitchPair`.

The [RV64 btcd switch](../../BtcLean/Impl/ISA/RV64/ExecuteSwitch.lean)
preserves both script headers through the first DropN call.
It checks the temporary tokenizer and all eleven copied words.
The next Step starts at depth one and opcode position zero.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSwitch`.

The [RV64 btcd return](../../BtcLean/Impl/ISA/RV64/ExecuteSplitSpend.lean)
checks both pushes and the final stack test at depth two. The
machine flags are zero. The specification requires witness
checking to be disabled or the selected witness to be empty.
The caller supplies the entry layout and reached services.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSplitSpend`.

[RV64.Execute.PushReady.dup](../../BtcLean/Impl/ISA/RV64/ExecuteDupStep.lean)
reads OP_DUP from a represented script, checks the live opcode record
and calls the linked [DupN(1)](../../BtcLean/Impl/ISA/RV64/ExecuteDupOne.lean).
The proof requires fewer than 201 previous charged operations, depth
1 through 1,000, the 1,003-slot array, the disabled write barrier and
a separate 156-byte helper region with stack guard clearance. Both
top slots refer to the original bytes. The checked path stops at
Step+214 before testing the new depth, which can be 1,001.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteDupStep`.

[RV64.Execute.smallMemEqual](../../BtcLean/Impl/ISA/RV64/ExecuteMemEqual.lean)
checks the linked RV64 Go comparison for one to 31 readable bytes
at distinct addresses. The four-byte loop feeds the final zero to
three bytes to the byte loop. The first mismatch leaves a nonzero
count. The actual return reports equality exactly when all input
bytes agree and preserves memory.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteMemEqual`.

[RV64.KeyHash.FindMarked.resume](../../BtcLean/Impl/ISA/RV64/EngineWitnessFindResume.lean)
checks the call to `scriptOpEnd` from +312 in `findAndDelete`.
Offset two advances to 23 without treating hash bytes as opcodes.
The four other in-bounds starts advance by one. Offset 25 returns
minus one without a script read. The return to +324 reloads the
saved loop state or selects +328 for the final deletion test.
The comparison and copy steps precede this conditional claim.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessFindResume`.

[RV64.KeyHash.FindTesting.advance](../../BtcLean/Impl/ISA/RV64/EngineWitnessFindAdvance.lean)
checks the RV64 comparison loop from +230 in `findAndDelete`.
The remaining length guards the call to `runtime.memequal`.
The complete signature push matches only at offset two, when
the full signature including its final byte equals the commitment.
The immediate repeat at 23 then fails the length test. The
checked opcode reader resumes from the first unmatched byte,
preserving the retained output prefix and deletion flag.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessFindAdvance`.

[RV64.KeyHash.FindAt.scan](../../BtcLean/Impl/ISA/RV64/EngineWitnessFindScan.lean)
checks the RV64 `findAndDelete` loop from +122 to the final
flag test at +328. Each retained interval fits the measured
capacity of 25. The checked trampoline invokes the bounded
`runtime.memmove` model on the actual readable and writable slices.
A match skips exactly the encoded 20-byte commitment. Otherwise
the output contains all 25 bytes. The final return follows this test.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessFindScan`.

[RV64.Execute.memEqual](../../BtcLean/Impl/ISA/RV64/ExecuteMemEqual.lean)
checks the linked runtime.memequal at distinct pointers to two
twenty-byte ranges. Five four-byte groups use only byte loads.
On the first difference the remaining counter stays positive.
A complete match leaves it zero. The checked return gives zero
or one accordingly, with unchanged memory. This helper does not
yet connect the comparison to the spending opcode.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteMemEqual`.

[Spend.KeyHashFixture.rvReject_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashRejectRV64.lean)
binds the zero-flag scriptCheck result to the actual RV64 Execute
return on a mismatch. The selected transaction slot and both scripts
come from the same layout that reaches the error. The final interface
is non-nil and the object contains code 21 and the 21-byte message.
Block weight supplies the input bound. The
[independent proof](../../BtcLean/Impl/ISA/Spend/KeyHashReject.lean)
derives the OP_EQUALVERIFY error before any signature check, for
every checker. No assumption about the signature is required.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashRejectRV64`.

[RV64.EngineWitness.KeyHash.baseVerifierIn](../../BtcLean/Impl/ISA/RV64/EngineWitnessBaseVerifier.lean)
uses the same [linked segments](../../BtcLean/Impl/ISA/RV64/EngineWitnessDigestLayout.lean)
from the constructor through legacy verifier entry. Memory outside those
segments is arbitrary. Both original slices, the comparison and the final opcode
call and the scratch choices refer to the same
run. The original entry theorems select the zero-filled memory via
`Segment.Installed.stock`. A caller can now install a full transaction
in the gaps. This result ends at the linked entry, before parsing
either cryptographic operand.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessBaseVerifier`.

[CloneAt.beginInputs](../../BtcLean/Impl/ISA/RV64/EngineWitnessCloneInput.lean)

The RV64 transaction copy uses the original source for both counts.
Given its entry and four type-size readbacks, the three linked requests
allocate the two pointer tables and the input rows. Each modeled
makeslice reply reads the type size, checks both count operands, clears
the requested extent and permits independent private stack contents.
The fresh grants retain the old permissions and add no executable bytes.
A zero count grants no bytes. The local header and both saved links
survive to the input loop test at +234.

[CloneInput.publish](../../BtcLean/Impl/ISA/RV64/EngineWitnessClonePublish.lean)
extends a copied prefix when the row copy and pointer write are supplied.
At an exhausted prefix, CloneInput.finish checks the fourth call and
retains all input records for the script and sequence passes. These
claims leave the initial type-size mapping and the loop body separate.
They establish neither a complete transaction copy nor a signing digest.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessClonePublish`.

[RV64.Execute.writerAnswer](../../BtcLean/Impl/ISA/RV64/ExecuteSigningTableAnswer.lean)
checks the measured cache miss and models a successful type assertion
with no cache publication. The two caller spills, arbitrary private stack
and 32-byte table delimit the memory effect. The concrete caller must
supply fresh storage and permissions.
[RV64.Execute.enterEncoder](../../BtcLean/Impl/ISA/RV64/ExecuteSigningEncodeEntry.lean)
starts separately at callback entry, checks the two closure loads and
method spill, and reaches the protocol-zero base encoder with link +60.
The two results leave the intervening runtime return and concrete
selected transaction to the caller.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSigningTableAnswer BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeEntry`.

[RV64.Execute.driverRequest](../../BtcLean/Impl/ISA/RV64/ExecuteSigningRequest.lean)
checks the exact LR.D.AQ at +108 on a single-hart memory snapshot.
The separate Sail interpretation requires aligned, reservable RAM.
The initial zero mask and empty key lead to runtime.typeAssert with
link +158. From that continuation, [driverCallback](../../BtcLean/Impl/ISA/RV64/ExecuteSigningCallback.lean)
checks the indirect callback and +176 link given the loaded closure.
These blocks do not provide a type assertion response.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSigningRequest BtcLean.Impl.ISA.RV64.ExecuteSigningCallback`.

[LegacyHashExample.signedSingle_publicRV64](../../BtcLean/Impl/ISA/Spend/LegacySignedPublicRV64.lean)
and [LegacyHashExample.invalidSingle_publicRV64](../../BtcLean/Impl/ISA/Spend/LegacyInvalidPublicRV64.lean)
select input two with method 0x83. Both parsed examples reach a concrete
RV64 Execute RET at zero depth. The valid equation gives nil and leaves
the verified byte one. The failed equation gives the linked error table
and error ten. These witnesses choose zero private scratch under the
same scoped services as the general theorem. Their respective
`signedSingle_executeRV64` and `invalidSingle_executeRV64` proofs retain
the independent scratch choices.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacySignedPublicRV64`
and `lake build BtcLean.Impl.ISA.Spend.LegacyInvalidPublicRV64`.

[KeyHashFixture.rvLegacyExecute_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyExecuteRV64.lean)
On RV64, after the missing-output SINGLE result, both handler
returns reach the final depth check. The checked Step consumes the
locking script and boxes DropN's ignored error. On true, PopBool
reads the one from the measured allocation. The condition, loop
and Execute returns deliver nil while preserving that byte. On
false, the empty slice gives ErrEvalFalse and the caller sees
error 10. Both branches prove depth zero and retire the original
public RET. The theorem assumes the same selected input, clear
flags, matching commitment, parse results, transaction bounds
and scoped runtime and cryptography services as the earlier path.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteRV64`.

[KeyHashFixture.rvLegacyPlaced_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPlacedRV64.lean)
The RV64 CHECKSIG handler tests the measured x10 result. Only the
true path uses a modeled one-byte allocation, in the free space
past the HASH160 object and before the conversion buffer. The
caller keeps every occupied byte outside the lower scratch, even
in higher windows. The linked byte store on true and the nil slice
on false feed the same capacity and barrier checks. The handler and
its callers return to Step +214 with the original cursor, count and
one decodable item. Execute has yet to check that item.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPlacedRV64`.

[KeyHashFixture.rvLegacyVerdict_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyVerdictRV64.lean)
At RV64 ECDSAVerify the three incoming slices meet the measured
lengths, capacities and access checks. The explicit primitive
uses the independent verification rule on those memory bytes.
Its no-growth response allows arbitrary lower stack contents and
records the seven argument spills. Four checked returns deliver
its bit at opcodeCheckSig+2048. The original caller still has
an empty stack with its prior capacity. Stack publication and
the outer Execute return are subsequent steps.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyVerdictRV64`.

[KeyHashFixture.rvLegacyCrypto_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCryptoRV64.lean)
After the exceptional SINGLE digest, RV64 btcd fills the 104-byte
checker record from the actual verifier and the returned digest.
The selected engine supplies a nil signature cache. Both checked
helper calls reach ECDSAVerify with the measured public key, DER
prefix and all 32 digest bytes. Evaluating the independent rule
on these three slices agrees with Script. This result stops at
primitive entry, before any service response or caller return.
The shared `VerifierDigest` interface retains the actual return
site, stack, slice and original signing memory. The checker reads
the key and signature from that caller and all digest bytes from
the returned slice. `SingleReturned.verifier` supplies these
facts on the missing-output branch.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCryptoRV64`.

[KeyHashFixture.rvOrdinaryPublic_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashOrdinaryPublicRV64.lean)
For two successfully parsed pushes with a matching public key,
the checked RV64 path returns the ordinary legacy digest to the
original verifier. The measured public key, shortened signature
and 32 digest bytes determine the scoped ECDSA response. Four
checked returns deliver its bit to CHECKSIG. Both stack updates
lead to the public nil test, agreeing with Script at depth zero.

The theorem excludes missing-output SINGLE. The earlier runtime
and cryptographic services retain their stated contracts, including
the empty serializer channel, no-growth guards, private stack
choices, SHA updates and modeled ECDSA verification. The universal
execution includes each admitted response. A separate witness
chooses zero for every private stack, including each record write.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicRV64`.

[LegacyHashExample.signedAll_publicRV64](../../BtcLean/Impl/ISA/Spend/LegacyHashAllRV64.lean)
Both RV64 fixtures spend input two using method one, with
successful key and signature parses. The signed example returns a
nil interface and keeps the one-byte true value. Changing the
second scalar by one returns the mapped error-ten interface after
verification. Both witnesses return at 0x5000 with depth zero.
The two corresponding universal claims cover every admitted
private stack choice.
Replay with `lake build BtcLean.Impl.ISA.Spend.LegacyHashAllRV64`.

[KeyHashFixture.rvLegacySigner_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySignerRV64.lean)
The RV64 signer reloads the result pointer at SP+232 and
copies the driver's 32 bytes to it in four groups of eight
checked byte transfers. The saved link at SP routes the return
to the base verifier at +76. The returned slice contains the
selected transaction's legacy digest, and the preserved frame
still refers to the same driver entry. This proof stops before
the signature check.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySignerRV64`.

[KeyHashFixture.rvLegacyDriver_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyDriverRV64.lean)
The RV64 driver copies the one-shot SHA result to a temporary
at SP+64, then to its caller at SP+112. Both copies run four
iterations of the same measured 72-byte loop. Each iteration
uses eight checked byte loads and stores and compares the new
source pointer with the end. The driver reloads the original
link and restores 104 stack bytes. At +502 in the signing
routine, the actual SP+8 contains the selected legacy digest.
The original result pointer and verifier link are still present.
The signing image and the original memory at hash-driver entry
follow the same encoder through both transaction loops and all
runtime choices. Each stage preserves the protected reads and the
verifier's caller frame up to the start of its result allocation.
The signer's own transfer and epilogue are checked separately
as local instruction blocks.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyDriverRV64`.

[KeyHashFixture.rvLegacySecond_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySecondRV64.lean)
The RV64 one-shot SHA service reuses the original HASH160
primitive's output and three argument stores. The actual +192
link, caller stack, goroutine, guard and 32-byte input all
come from the preceding calls. The service takes arbitrary
private stack bytes below the driver and assumes no stack
growth. The driver sees the exact independent legacy digest at
SP+8. The link at SP still points into the signing routine.
This result precedes the driver's two copy loops.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySecondRV64`.

[KeyHashFixture.rvLegacySum_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySumRV64.lean)
The RV64 driver reloads the receiver and calls Sum with a nil
prefix. Its explicit SHA service reads the stream, finalizes it
and returns a fresh 32-byte slice with capacity 32. The service
assumes this allocation and the no-growth path. It allows arbitrary
lower stack contents and four argument spills. The reached +188
continuation and trampoline forward the actual bytes to the
one-shot SHA handler with link +192. The checked readback and
mathematical second hash agree with the selected signing digest.
The one-shot service and subsequent copies remain outside this claim.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySumRV64`.

[KeyHashFixture.rvLegacyMessage_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyMessageRV64.lean)
The final RV64 SHA write appends the measured four signing bytes
to the serialized body. The same explicit SHA service consumes
the checked slice and keeps the two return links for every
private stack choice. The binary writer and callback return
nil through +104 to the double-hash driver at +176. The receiver
read through the driver's saved word now holds the independent
legacy preimage. Mathematical finalization and a second hash of
that state give the selected legacy signature digest. This
claim stops before the driver's two hash calls.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyMessageRV64`.

[KeyHashFixture.rvLegacyTagWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagWriterRV64.lean)
The RV64 byte-order method stores the four lanes of the actual
signing method in its allocated slice. The fast encoder link
survives the two enclosing stores. Both returns lead back to
the binary writer, which reloads the size, pointer and interface
and calls the measured SHA method at slot +24. Its receiver
still holds the entire modified body. The actual four-byte
argument agrees with the UInt32 codec. The proof stops at SHA
entry with return link +134. A separate lemma checks the binary
writer epilogue given the returned error pair.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagWriterRV64`.

[KeyHashFixture.rvLegacyTagMethod_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagMethodRV64.lean)
The RV64 binary writer reloads the four-byte allocation and the two
interface pairs before entering the fast encoder. Its 184-byte
frame preserves the previous link. The actual type hash and
UInt32 pointer select the method load through the original
little-endian table at +32. The call to PutUint32 passes the
allocated slice, the value word and the measured return link
at +1288. The digest still holds the earlier transaction body.
A separate prologue lemma checks the receiver and length before
the first method store.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagMethodRV64`.

[KeyHashFixture.rvLegacyTagBuffer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagBufferRV64.lean)
The RV64 binary writer saves six interface arguments. The linked
size helper reads the type hash and checks the UInt32 pointer,
then returns four and a nil slice to +72. The writer saves this
count and requests four bytes with capacity four. The external
no-growth allocator checks the loaded byte descriptor and supplies
four fresh zero bytes above the buffer returned to the channel.
For every lower private stack choice, BinaryWrite resumes at +98
with the original digest and method pointer. The method has yet
to be encoded or hashed.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagBufferRV64`.

[KeyHashFixture.rvLegacyTagCall_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTagCallRV64.lean)
The RV64 callback tests the returned interface, loads the selected
method and copies its four bytes into a local word. It reloads both
original writer words, builds the little-endian and UInt32 interfaces
and reaches BinaryWrite through the measured trampoline with link +104.
The actual little-endian table names PutUint32. The receiver still holds
the encoded signing body. A separate return lemma checks the callback
epilogue on a nil response. The entry proof stops before the method is
appended to that stream.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTagCallRV64`.

[KeyHashFixture.rvLegacyReleased_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyReleasedRV64.lean)
The RV64 send uses the linked entry and the measured slice.
The external nonblocking channel service accepts the original
eight-byte buffer on the private empty-channel path and may
alter private stack bytes below the release link. The actual
returns to +220 and then +60 reload the two saved nil words.
The callback still has the four-byte signing method and the
full edited body in its SHA stream. It retains the two saved
writer arguments, the original caller links, the receiver and
result pointers, the linked allocator and its byte descriptor.
This result precedes the method write and hash finalization.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyReleasedRV64`.

[KeyHashFixture.rvLegacyDefer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyDeferRV64.lean)
The encoder stores its two nil results, disarms the defer byte
and invokes the closure originally installed before the body
call. The checked 48-byte release frame loads the same channel
and copies the original eight-byte slice into its send element.
The trampoline reaches the nonblocking send with link +52.
The arguments satisfy the private empty-channel send relation.
This proof stops at entry. The return blocks for both links are
also checked separately.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyDeferRV64`.

[KeyHashFixture.rvLegacyBodyWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBodyWrittenRV64.lean)
After both counted vectors, the saved base-encoding flag sends
the RV64 body directly to the lock-time load. The four stores
use the word at offset 56 in the working transaction. The same
writer receives those bytes with link +548. Its guarded response
and the checked body return reach TxEncode +202 with a nil error,
the deferred buffer release still active and the complete edited
transaction in the SHA stream. Each write preserves the original
channel handle and linked release helpers under the caller’s
existing assumptions. This result precedes the deferred
release, four-byte hash type and final digest calculation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyWrittenRV64`.

[KeyHashFixture.rvLegacyOutputsWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputsWrittenRV64.lean)
The RV64 loop serializes every effective output in order. At
each active index the writer receives the actual amount, CompactSize
script length and script bytes, with three independent private
stack choices. A blanked SINGLE row uses a nil slice of length
zero. Each original script fits the retained transaction pool.
The checked returns reach +216 and +464 before the cursor advances.
At equality the body reaches +476 with the transaction version
and both complete counted vectors in the SHA state, including
for an empty output list. This result stops at the witness test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsWrittenRV64`.

[KeyHashFixture.rvLegacyOutputLength_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputLengthRV64.lean)
The nil result at WriteTxOutBuf +168 leads to a reload of the
original output slot and its script header. The linked counted-byte
call uses the measured pointer, length and capacity, and a separate
stack choice for the CompactSize write. The SHA prefix at
WriteVarBytesBuf +86 includes the amount and script length, including
a zero length for blank SINGLE outputs. The +216 return block is
checked separately. This result stops before sending the payload.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputLengthRV64`.

[KeyHashFixture.rvLegacyOutputAmount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputAmountRV64.lean)
The RV64 output helper reads the active row's amount and
writes all eight bytes in little-endian order. The loaded writer
method receives the full measured scratch slice. Each modeled
SHA response appends those bytes after the counted vector prefix
and returns to WriteTxOutBuf +168. The original script and caller
link survive each private stack choice. An empty vector still
exits the loop directly. This result stops before the script.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputAmountRV64`.

[KeyHashFixture.rvLegacyOutputWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputWriterRV64.lean)
The RV64 serializer saves the effective output count and checks
the signed cursor at TxEncodeBody +430. At equality, the reached
state passes to +476 without a row read. Otherwise the actual
slot points at a copied output. WriteTxOutBuf receives that row
with the original writer and scratch slice, and link +464. The
amount, script address, length, capacity and payload agree with
the edited signing transaction. The back edge is checked under
a nil return. This proof ends at the first call or the empty exit.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputWriterRV64`.

[KeyHashFixture.rvLegacyOutputCount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputCountRV64.lean)
At TxEncodeBody +362 the RV64 encoder reads the edited output
count from the live transaction, including zero for NONE. It uses
the same eight-byte scratch buffer for the short, FD and FE forms.
The FE arm writes the marker and four little-endian bytes, then
calls the loaded SHA method with length five. The method returns
under a separate private stack choice. The +384 continuation has
a nil error and the exact version, counted inputs and output count
in the stream. No output record has been sent yet.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputCountRV64`.

[KeyHashFixture.rvLegacyInputsWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputsWrittenRV64.lean)
For the regular legacy signing path on RV64, the number of
remaining effective inputs decreases at every checked loop back
edge. At each index, the independently chosen scratch for each
of the five SHA writes is still arbitrary. The actual comparison
exits at the measured length before any read past the last entry.
At TxEncodeBody +362 the receiver contains exactly the version
and the independent counted input encoding in order. The signing
transaction and caller registers survive. This stops at the output
branch, before sending the output count, lock time and method.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsWrittenRV64`.

[KeyHashFixture.rvLegacyInputWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputWrittenRV64.lean)
For an active RV64 input the payload call reloads the same script
words saved before its count. Its SHA request reads zero bytes from
a nil slice or the exact measured length from the selected program,
including a shortened program that still has capacity 25. The
sequence transfer uses the four bytes at row offset 88. The five
writer calls have independent private stacks and together advance
the actual stream by exactly the next independently encoded input.
The first row returns to +350 with both error words nil.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWrittenRV64`.

[KeyHashFixture.rvLegacyScriptLength_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScriptLengthRV64.lean)
The RV64 input writer passes the three measured script fields
to WriteVarBytesBuf. It saves the full slice, sends the actual length
through WriteVarIntBuf and checks both caller links after its SHA
reply. The receiver at +86 contains the prior outpoint and the exact
count, including zero on an omitted input. The separate payload call
and return blocks are checked individually here. This prefix ends
before invoking the payload writer.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptLengthRV64`.

[KeyHashFixture.rvLegacyOutpoint_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutpointRV64.lean)
On RV64, the outpoint helper reads the 32-bit output index
from the same copied row as the previous hash. Its checked stores
fill four of the eight scratch bytes. The live SHA method receives
exactly those four bytes, and each independent private stack choice
returns the full prefix to the input helper at +80. This covers the
first effective outpoint, including singleton selection. The low-level
word proof also covers the matching sequence store site. The input
script and sequence still follow this return.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutpointRV64`.

[KeyHashFixture.rvLegacyInputHash_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputHashRV64.lean)
On RV64, the input writer enters the outpoint helper and reads
the SHA method from the live interface. All 32 previous-hash bytes
come from the current row via the earlier allocation. The SHA request
uses this particular read grant for the source. The stack, code and
receiver keep their original permissions, as do the prior calls.
At +92 the receiver contains the version, effective input count and
first transaction ID. The same update works at any active cursor
with its earlier prefix. The output index still follows this write.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputHashRV64`.

[KeyHashFixture.rvLegacyInputWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputWriterRV64.lean)
On RV64, the ordinary signing encoder follows the nil count result
to the actual +316 test, then calls the linked input writer with
a +350 continuation. Its measured table slot identifies the edited
record for the first effective input. The hash, index, counted script
and sequence all come from that row. The same slot argument works
at any active cursor. Separate back-edge and exhaustion lemmas
require a completed input and prefix, respectively. This result
stops on entry to the first input writer.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWriterRV64`.

[KeyHashFixture.rvLegacyCountWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCountWrittenRV64.lean)
On RV64, the ordinary btcd encoder reaches the +258 continuation
of the transaction body method. The version and CompactSize count of
the effective signing inputs occupy the same SHA stream, including
the ANYONECANPAY case. The one-byte and FD encodings follow actual
stores to the eight-byte buffer. Both paths call the loaded writer
and use the existing SHA service with independent scratch. The caller
recovers the edited transaction and a nil error before the first
input record. The helper covers counts below 65536.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCountWrittenRV64`.

[KeyHashFixture.rvLegacyInputCount_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputCountRV64.lean)
The checked RV64 encoder reads the base encoding selector and skips
the witness marker. At the linked CompactSize entry, the count in x13
is the actual slice length and the length of the independent signing
input list, including the single selected input for ANYONECANPAY.
The receiver still holds the version prefix. The count bytes have
yet to be emitted.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputCountRV64`.

[KeyHashFixture.rvLegacyVersionWritten_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyVersionWrittenRV64.lean)
The first RV64 SHA write reads the actual version slice, prior
state and receiver counts. The scoped SHA service appends just
those four bytes and returns with a nil error. The two counters
now read four. Finalizing here would give the independent hash of
only those version bytes. The body still holds its eight arguments,
the armed release and the original writer method after arbitrary
private scratch and the modeled argument spills. At +136 the
remaining transaction fields still await serialization.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionWrittenRV64`.

[KeyHashFixture.rvLegacyVersion_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyVersionRV64.lean)
The RV64 transaction body saves its link, checks the scratch
capacity and loads the low version word from the edited header.
Three logical shifts and four byte stores supply the four-byte
writer argument. The indirect call reads its target from the
live method table at offset 24 and links back to +136. The
initial hash state, caller links, saved arguments and armed
release are intact. The writer has yet to consume these bytes.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionRV64`.

[KeyHashFixture.rvLegacyBody_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBodyRV64.lean)
After the empty receive and allocation, the RV64 encoder saves
the slice and reloads the pool handle. Its armed release has the
same buffer, length and capacity as the linked transaction-body
call. At entry the real +202 link, five original arguments and
writer method survive. All eight SHA-256 words still have their
initial values. Reading the effective transaction through x10
and the saved tag through the stack pointer gives the independent
legacy preimage. The body has yet to serialize its first byte.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyRV64`.

[KeyHashFixture.rvLegacyScratch_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScratchRV64.lean)
The private pool starts empty. The receive service uses the actual
channel and nil destination and returns the failed receive flag.
The pinned RV64 encoder then calls makeslice through the measured
trampoline with the byte descriptor and length and capacity eight.
The modeled allocation returns eight fresh zero bytes at +124.
Both no-growth services may independently overwrite the private
stack below the caller link. The argument slots, method and links
remain intact. This result precedes the first transaction write.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScratchRV64`.

[KeyHashFixture.rvLegacyReceive_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyReceiveRV64.lean)
The RV64 encoder saves the five transaction arguments in the caller
area and clears a local slice. Its linked receive call uses that
writable destination and the installed channel word. Both callback
links and the saved signing method survive through the real +92 call
link. The empty receive relation assumes a private pool that starts
empty. Execution here ends at the runtime call.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyReceiveRV64`.

[KeyHashFixture.rvLegacyPool_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPoolRV64.lean)
The RV64 serializer fixture adds nine callable helpers and two
read-only records at their linked addresses. It models the nonzero
channel word after Go initialization. The original HASH160 fixture
supplies the one-shot SHA-256 method and its trampoline. The eleven
serializer images, both SHA ranges and the channel handle survive
the same transaction edits and writer invocation. Both the receive
target and trampoline are executable. The result stops at
encoder entry, before any runtime channel operation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPoolRV64`.

[KeyHashFixture.rvLegacyEncoder_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyEncoderRV64.lean)
The selected RV64 callback saves both writer words and loads the
transaction and method from its closure. It calls the linked encoder
at protocol zero with base encoding and link +60. Reading the incoming
transaction and the four-byte method spill yields the independent
legacy signing preimage and digest under the Lean codec. The writer
method, empty digest, caller links and guard remain in that memory.
The client has yet to write the transaction bytes.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyEncoderRV64`.

[KeyHashFixture.rvLegacyCallback_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCallbackRV64.lean)
The RV64 driver calls the loaded function through the closure pointer
and links at +176. The callback receives the dynamic writer and the
initialized SHA-256 state. Its captured addresses read the same
edited input and output arrays, effective scripts and signing method.
Encoding those data with the independent Lean codec gives the legacy
signing preimage. This claim stops before the callback runs.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCallbackRV64`.

[KeyHashFixture.rvLegacyTable_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTableRV64.lean)
The selected RV64 driver reaches the checked assertion call through
the aligned cache pointer. The runtime contract models successful
type lookup without cache publication. Its two upper argument spills,
independent private stack and fresh 32-byte table leave the original
digest, callback pointer and both caller links intact. The table derives
its method from the loaded hash interface. The result stops at +158
before the driver calls the callback.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTableRV64`.

[KeyHashFixture.rvLegacyReset_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyResetRV64.lean)
The RV64 signing driver spills the allocated digest address and
calls Reset through the linked trampoline. The fresh selector byte
chooses SHA-256. The checked stores install eight initial words and
clear both counters before the method returns through the +100
link. Reloading the saved pointer yields the complete initial state.
Both outer links and the closure remain live. The driver has yet
to access the writer cache.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyResetRV64`.

[KeyHashFixture.rvLegacyHashState_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyHashStateRV64.lean)
The RV64 driver saves its link and serialization closure, clears
the 32-byte caller result with four checked rounds and calls the
allocator with the mapped digest descriptor. The modeled response
clears a fresh 120-byte record and allows arbitrary private stack
bytes. Both outer links, the closure and mapped Reset method remain
available at +94. The fixture uses an initially empty assertion cache.
The driver has yet to call Reset.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyHashStateRV64`.

[KeyHashFixture.rvLegacyWriter_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyWriterRV64.lean)
The checked signing caller saves its result pointer, captures the
serialization callback, working transaction address and four-byte
method, then calls DoubleHashRaw with link +502. Reading through x10
recovers the ordinary signing preimage via the Lean codec. All
thirteen serializer images are mapped, including both trampolines.
This site uses a direct call. The driver and its callback have yet
to run.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyWriterRV64`.

[KeyHashFixture.rvLegacyBuffer_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBufferRV64.lean)
The checked RV64 allocation passes the mapped 32-byte array type
and sets the ordinary +472 link. An explicit no-growth allocator
response checks the guard, type and actual link, clears precisely
32 bytes and allows arbitrary private stack contents. All four
copy arrays, the working header, selected script and method survive
that response. The result stops before writer setup.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBufferRV64`.

[KeyHashFixture.rvLegacyPreimage_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPreimageRV64.lean)
At +460 both RV64 signing slices refer to the measured script
bytes. The independent codec reads the working transaction at
stack offset 72 and the full method at offset 272. The resulting
preimage and digest agree with the original selected input for
both script forms and all nonexceptional modes. This checks the
contents of the reached memory. The client serializer and digest
driver have yet to run.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyPreimageRV64`.

[KeyHashFixture.rvLegacyInputSlice_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputSliceRV64.lean)
The RV64 test at +414 reloads the complete saved method. With
ANYONECANPAY set, the caller checks both ends of the singleton,
adjusts the pointer to the selected input slot, and stores one
as the length and the remaining capacity. The three writes leave
the edited outputs intact. Both paths reach +460 before allocation.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputSliceRV64`.

[KeyHashFixture.rvLegacySequences_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySequencesRV64.lean)
The RV64 tests at +702 and +754 visit the complete input table.
The selected position skips the write. Each other position checks
the current count again and clears precisely the four bytes at
offset 88 of the referenced input. The copied output array and
both script forms survive. Both checked loops and the unchanged
path reach +414 before the ANYONECANPAY test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySequencesRV64`.

[KeyHashFixture.rvLegacyBlanked_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBlankedRV64.lean)
The RV64 SINGLE loop reads the output count and current slot
twice. Both reads pick the same copied output. The four stores
set the amount to minus one and the script to an empty slice.
The selected output is unchanged. The loop runs zero times at
index zero. The caller reloads the input count and starts the
sequence loop at +702. NONE reaches +754 and the other base
types reach +414 without changing an output record.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBlankedRV64`.

[KeyHashFixture.rvLegacyMode_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyModeRV64.lean)
The RV64 caller reloads the low five bits at +360. NONE sets the
working output count to zero and reaches the sequence loop at +754.
For in-range SINGLE the selected index plus one fits the original
output capacity. The caller writes that count and starts the output
loop at +614. All other base types keep the original count and reach
the input-slice test at +414. Each nonempty output slice points to
the copied table, and all three paths retain the completed scripts.
This claim precedes the mode-specific record edits.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyModeRV64`.

[KeyHashFixture.rvLegacyScripts_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScriptsRV64.lean)
After the checked RV64 copy returns at +136, eight fields pass
through the temporary transaction into the working header. The saved
script pointer between the headers is unchanged. Each +242 test reads
the original count from a register. The selected position receives
the script, its measured length and capacity 25. Every other header
receives three zero words. The pointer table and row accesses use only
the existing typed grants. The exhausted test reaches +360 with all
outpoints, sequences and output records unchanged. Mode-specific
sequence and output edits follow this test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptsRV64`.

[KeyHashFixture.rvLegacyCopied_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCopiedRV64.lean)
After both RV64 copy loops finish, the helper transfers eight words
from its local transaction at SP + 136 to the adjacent return area at
SP + 72. The final block loads the signed version, both new table
slices and the unsigned lock time before returning to the signing
routine at +136. The original transaction, selected script and input
index survive all four allocator replies. The input edits and digest
computation follow this return.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCopiedRV64`.

[KeyHashFixture.rvLegacyOutputs_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyOutputsRV64.lean)
The RV64 output loop reads the original count and pointer table after
the fourth allocation. At +502 it compares the cursor with the measured
length before touching a record. The four source words supply the amount,
script length, capacity and pointer. A second bound and barrier check
precede pointer publication. At +628 every copied input and output
retains its original fields, including the zero-output case. This
endpoint precedes the return of the local transaction to the signer.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsRV64`.

[KeyHashFixture.rvLegacyInputs_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyInputsRV64.lean)
The RV64 copy loop advances the source pointer eight bytes at a time.
At each checked +234 test it either transfers the next input with twelve
word loads and stores or branches to the output allocation. The checked
pointer publication extends the copied prefix by exactly one 96-byte row.
Both lengths bound the cursor. The output request and fourth modeled
response preserve the completed input table, including the case of no
outputs. The result stops at +476 before the output loop.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsRV64`.

[KeyHashFixture.rvLegacyTyped_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyTypedRV64.lean)
The selected RV64 caller reads the input and output record layouts
and their pointer types from the same mapped memory. The modeled
makeslice responses use the measured sizes to grant and clear the two
pointer tables and the input rows. Each response has an independent
private stack. The checked path stops at the input test with index zero,
the original transaction and the newly constructed local header.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyTypedRV64`.

[KeyHashFixture.rvLegacyClone_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyCloneRV64.lean)
After the separator filter returns, the RV64 signing routine saves
all three script words and passes the original transaction to
shallowCopyTx. The call uses the +136 link and the original permissions.
The prologue saves that link, clears its 64-byte local and reads the
input count from the engine's transaction. The checked trampoline
reaches makeslice with the +90 link, 0x4c1240 type argument and
that count as length and capacity. The result stops at this request,
before a descriptor interpretation, allocator reply or record copy.
Separate instruction proofs identify the other three request sites,
the copied header fields and the input loop's initial cursor.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyCloneRV64`.

[KeyHashFixture.rvLegacyStripped_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyStrippedRV64.lean)
For the ordinary signing branch, the RV64 proof follows each
checked Next return and each published opcode through removeOpcodeRaw.
The cursor advances by a whole token, so a separator byte within the
20-byte commitment remains data. At exhaustion the filter reloads the
same pointer, length and capacity and returns to +124 with the outer
signing link intact. The returned bytes equal the independent legacy
separator filter on both the four-byte and 25-byte scripts. This
result stops before the transaction copy and ordinary digest.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyStrippedRV64`.

[KeyHashFixture.rvLegacyStrip_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyStripRV64.lean)
Except for missing-output SINGLE, the RV64 signing routine passes
the measured script and byte 171 to removeOpcodeRaw. The filter saves
its +124 link, clears the local tokenizer and initializes its slice
and ordinal. Its first Next call receives the same bytes at offset
zero and a +172 link back to the filter. This result stops at Next
entry, before any token test.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyStripRV64`.

[KeyHashFixture.rvLegacySingle_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacySingleRV64.lean)
For SINGLE without a matching output, the RV64 client passes the
pinned 32-byte type to newobject. The explicit allocation service
returns fresh zeroed storage with independent private stack bytes.
The client writes one to byte zero and returns the slice to the base
verifier at +76. Reading the 32 bytes yields the independent legacy
digest for the same method, selected transaction and script code.
This covers the exceptional digest, leaving ECDSA verification open.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacySingleRV64`.

[KeyHashFixture.rvLegacyBranch_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBranchRV64.lean)
The RV64 client saves the complete method before testing its
low five bits. Only SINGLE executes the signed comparison between
the selected input index and the transaction's output count. When
the input has no paired output, SINGLE reaches +84. Every other
case reaches +116, still holding the original measured script.
Both branches preserve the two helper images and the array type.
This proof stops before the allocation or script processing.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchRV64`.

[KeyHashFixture.rvLegacyHash_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyHashRV64.lean)
After signature removal, the RV64 base verifier reads the parsed
method and engine from the saved receiver. The linked call sets
the return address to +76 and passes the selected input index,
the engine's stripped transaction and the returned script slice.
Both allocator scratch choices remain independent. The helper's
code and SINGLE descriptor are installed in this same caller.
This claim stops at entry to calcSignatureHash.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyHashRV64`.

[KeyHashFixture.rvLegacyRemoved_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyRemovedRV64.lean)
checks both RV64 returns on the same selected key-hash input.
The deletion routine returns either the original 25-byte script
or the separate four-byte result after an empty final move.
At +84, `removeSignature` compares the result with the original
saved length. Its return to the base verifier at +54 carries the
exact independent scriptCode and deletion flag. Both allocator
scratch choices remain independent. The proof checks the existing
runtime contracts and preserves the original receiver and links.
It ends before the base method computes the signing digest.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovedRV64`.

[KeyHashFixture.rvLegacyScan_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyScanRV64.lean)
continues through the first allocation in `findAndDelete`. The
checked prologue saves the original link and five argument words
and calls the byte allocator for a distinct 25-byte buffer. Each
of the two allocator responses may use its own private scratch.
The return to +84 reaches +122 with both cursors, the output
length and the deletion bit zero. The comparison loop follows.
Replay with `lake build BtcLean.Impl.ISA.Spend.KeyHashLegacyScanRV64`.

[KeyHashFixture.rvLegacyFind_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyFindRV64.lean)
models the RV64 byte allocation with arbitrary private stack bytes
below the caller link. The three header paths meet at +284 with
capacity equal to the encoded length. The checked caller saves the
result and reaches the linked `runtime.memmove` trampoline. Its
modeled copy uses the actual destination, source and length. The
checked encoder returns to +68 in `removeSignature`. The call to
`findAndDelete` with link +84 receives the original 25-byte script
and the complete encoded signature, including the final hash type.
Reading these operands gives the independent Script deletion inputs.
The claim ends at entry to the deletion loop.

[KeyHashFixture.rvLegacyPattern_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyPatternRV64.lean)
follows the RV64 removal helper through its +68 call to the push
encoder. The measured signature length selects one header byte up
to 75 payload bytes, two through 255 and three through 520. The
trampoline into `runtime.makeslice` preserves the byte descriptor,
zero initial length and matching capacity, with the selected return
link at +244, +202 or +86. The original signature, locking script
and both caller links remain available. The proof stops before the
allocation reply.

[KeyHashFixture.rvLegacyRemoval_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyRemovalRV64.lean)
checks the RV64 base verifier's stack guard, two link stores, receiver
spill and both header loads through the call to `removeSignature` with
link +54. The caller maps the eight legacy helper ranges alongside the
previous images. The full signature and 25-byte script at this call
determine the same independent script code. The proof stops at entry
to the removal helper.

[KeyHashFixture.rvLegacyBase_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyBaseRV64.lean)
checks the RV64 wrapper's stack guard, link stores and tag branch.
It passes the embedded receiver in x10 at the actual base verifier
entry with link +68. The transaction, script and two signature lengths
still yield the independent legacy check. The proof stops before the
first instruction of the base method.

[KeyHashFixture.rvLegacyDigest_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashLegacyRV64.lean)
uses the reached RV64 signature verifier entry after both modeled
parsers succeed for a matching key hash. The receiver in x10 supplies
the full signature for deletion, the DER prefix, key, locking script,
transaction and selected index. Reading these fields gives the exact
legacy digest used by Script with clear flags. The checked client
path ends before the verifier executes.

[KeyHashFixture.rvParseReject_of_weight](../../BtcLean/Impl/ISA/Spend/KeyHashFailedParseRV64.lean)
ties the independent false Script result to the RV64 Execute return
for a matching key hash and either failed parse. The transaction,
selected input and spent script supply both callers. The proof reads
back both scripts and the final x10 value, using the modeled Go,
hash and parsing services with flags clear.

[RV64.EngineWitness.KeyHash.verifierRejected_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierRejected.lean)
continues after CHECKSIG on either failed parse. The depth and
cursor tests lead to DropN and the linked final condition check.
PopBool removes the nil slice and returns false. The two conversions
use the existing responder. Execute returns error 10 through the
public link with zero remaining items and a non-nil interface.
A successful parse still stops at the real verifier entry.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRejected`.

[RV64.EngineWitness.KeyHash.verifierStored_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierStored.lean)
follows the parse-error branch from CHECKSIG+2054. The handler
checks the legacy receiver, flags, capacity and write barrier,
then writes depth one and the nil slice into the allocated stack.
Its own return and both enclosing returns reach Step+214 with
cursor 25, opcode index four and four charged operations. The
depth test and final stack evaluation remain outside this claim.
Successful parsing still reaches the linked verification method.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierStored`.

[RV64.EngineWitness.KeyHash.verifierClassified_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierClassified.lean)
continues the RV64 parse-error arm to CHECKSIG+2054. The modeled
allocator returns a fresh zeroed 24-byte target. The external
`errors.As` model covers only the linked leaf `*errors.errorString`
and a `txscript.Error` destination. Its type comparison reads the
actual descriptors. Both services allow independent lower-stack
contents, and the classifier spills all four argument words. The
checked branch bypasses signature verification and supplies zero.
A successful parse stops at the real verifier entry.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierClassified`.

[RV64.EngineWitness.KeyHash.verifierRouted_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierRouted.lean)
reaches `sigVerifier.Verify` with the actual receiver at SP+432
and return link +2048 on success. On parse failure CHECKSIG saves
both error words and enters `runtime.newobject` with link +1996.
The original size word and sixteen additional bytes agree with the
linked script-error type header. The pointer and interface tables
identify the requested type as distinct from the incoming parse
error. This result stops at call entry on both paths.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRouted`.

[RV64.EngineWitness.KeyHash.verifierCopied_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierCopied.lean)
continues the RV64 handler through two copies of the returned object.
Both loops use the same 108 bytes at +1738 and +1856. Four passes
plus the tail copy 36 words. The real interface test reaches +2032 on
success with a tagged verifier at SP+432 or +1978 on failure with a
cleared object and the parse error. `Copied.fields` and `.program`
recover the inputs and the active locking script. The handler reloads
the original receiver and signature length. This branch precedes
verification and the error classification call.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierCopied`.

[RV64.EngineWitness.KeyHash.verifierConstructed_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierConstructed.lean)
traces both constructor exits back to `opcodeCheckSig` +1728.
Each clears 288 bytes. The success path writes tag one and copies the
112-byte record. `Constructed.fields` covers the engine, signatures,
key, script and hash type without constraining the padding above it.
`Constructed.transaction` and `.program` recover the selected body
and locking bytes. `Constructed.rejected` excludes independent ECDSA
verification for every digest on failure. The key and signature parse
services remain modeled. This return precedes verification on success.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed`.

[RV64.EngineWitness.KeyHash.verifierRecord_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierRecord.lean)
returns to `newBaseSigVerifier` +132 after the enclosing parser clears
its 112-byte record. Success fills the record with the engine, the full
and shortened signatures, the key, the 25-byte locking script and the
hash type. Failure keeps the record empty and returns both error words.
`VerifierRecord.accepted` identifies success by the nil interface even
for hash type zero. `VerifierRecord.rejected` excludes independent ECDSA
verification for every digest on failure.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRecord`.

[RV64.EngineWitness.KeyHash.verifierSelected_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierSelected.lean)
branches on the returned interface at `parseBaseSigVerifier` +134.
A non-nil interface reaches +356 with both error words intact.
Success reaches +220 after loading script index one, applying the zero
separator and testing the shortened signature against its capacity.
`VerifierSelected.program` reads all 25 bytes through the resulting
script pointer. Both branches stop before writing the result.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierSelected`.

[RV64.EngineWitness.KeyHash.verifierReturned_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierReturned.lean)
follows the RV64 value parser back to `parseBaseSigVerifier` at +134.
Both failure blocks read the same linked `errECDSAParse` interface.
The transaction fixture retains its interface table, error object and
44-byte message. A non-nil error rules out independent verification for
every digest. A nil error returns the original hash type, including zero.
The two parser services remain explicit models. Their success leaves
the signature check open.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReturned`.

[RV64.EngineWitness.KeyHash.verifierParsed_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierParsed.lean)
checks the branch on the key parse result at +252. A failed key reaches
+320 directly. Otherwise the caller loads the selected signature without
its hash type byte and calls `ECDSASignatureParses` with link +270. The
two modeled parser services read the actual slices, spill their pointers
and use independent scratch below the caller. Their answers come from
the Lean SEC1 and lax DER checks. The proof stops before the value
parser returns and makes no claim of signature validity.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParsed`.

[RV64.EngineWitness.KeyHash.verifierKey_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierKey.lean)
checks both RV64 encoding helpers against the original engine's zero
flags. Their nil returns at +222 and +238 let the value parser reload
the key from its saved slice header. The call to `ECDSAPubKeyParses`
sets the return link to +252 and preserves the hash type, signature and
selected transaction. This proof stops before the parser reads the key.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierKey`.

[RV64.EngineWitness.KeyHash.verifierEncoding_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierEncoding.lean)
checks the RV64 parser's final-byte load from the selected nonempty
signature. The byte is saved at SP + 44. With flags clear the linked
`checkSignatureEncoding` call passes the original pointer and capacity,
the length and bytes of `signature.data.dropLast`, and the engine
containing the same stripped transaction. A one-byte signature gives
an empty prefix. The link is +222 and the checker itself has yet to run.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEncoding`.

[RV64.EngineWitness.KeyHash.verifierParser_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierParser.lean)
checks the RV64 constructor and parser calls for the same matching key
hash. The constructor uses the same 56-byte clear loop as CHECKSIG.
Both payloads remain readable, the parser saves the seven argument
words, and the links at +132, +134 and CHECKSIG +1728 are retained.
The engine in x16 still carries the selected stripped transaction,
zero flags and locking index one. This reaches `parseBaseSigAndPubkey`
before reading the hash type or validating either operand.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParser`.

[RV64.EngineWitness.KeyHash.verifierTransaction_of_weight](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierReceiver.lean)
derives the record and script bounds from block weight. For a matching
legacy key hash, the reached constructor takes its engine in x16. The
eight header words at x16 + 8 designate the represented input and
output tables. The index at x16 + 72 selects the actual input, both
script headers survive and the active script index is one. The code
separator remains zero and the cache pointers are nil. The fixture
uses the stripped transaction with empty witness slices. This check
ends before the constructor parses the signature and key.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReceiver`.

[RV64.EngineWitness.KeyHash.verifierTransaction](../../BtcLean/Impl/ISA/RV64/EngineWitnessVerifierTransaction.lean)
loads the nine signature methods alongside the earlier symbols.
After the two stack pops, both object clears and the checked call,
the original header at `0x2000`, pointer tables, nested records and
all script bytes still represent the selected stripped transaction.
The key and signature arguments match the two pushes and the
locking script is present at `0x9000`. This result stops at
`newBaseSigVerifier`. It does not yet identify the copy of the
transaction inside the engine or prove signature verification.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessVerifierTransaction`.

[RV64.EngineWitness.KeyHash.baseVerifier](../../BtcLean/Impl/ISA/RV64/EngineWitnessBaseVerifier.lean)
continues the matched path using the reached engine's zero flags
and absent witness state. The two 56-byte loops at +330 and +1656
have identical pinned bytes. Each writes inside a separate
288-byte object. The call reaches `newBaseSigVerifier` at 0x2d4530,
with its link back to +1728. The key and signature in x10–x15
retain their source bytes. This result stops at the call target
before mapping or executing the callee.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessBaseVerifier`.

[RV64.EngineWitness.KeyHash.checkSigPopped](../../BtcLean/Impl/ISA/RV64/EngineWitnessCheckSigPopped.lean)
continues the same matched input through two calls to nipN.
The first returns the key to +72. The second returns the signature
to +94. The main stack is empty, both headers and their original
bytes remain readable, and the handler frame still holds the key
header, engine pointer and dispatcher link. Neither signature
parsing nor signature verification is claimed.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPopped`.

[RV64.EngineWitness.KeyHash.checkSigLoaded](../../BtcLean/Impl/ISA/RV64/EngineWitnessCheckSigLoaded.lean)
adds the pinned 2,578-byte RV64 opcodeCheckSig body at 0x2cd808
to the caller layout. Both the handler and nipN remain executable
at the reached CHECKSIG call. The thread guard still reads 0x7000.
The proof stops at entry, leaving the signature unchecked.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLoaded`.

[RV64.EngineWitness.KeyHash.checkSigDispatch](../../BtcLean/Impl/ISA/RV64/EngineWitnessCheckSigDispatch.lean)
continues the matching branch through the read of byte 172.
The cursor reaches 25, the opcode index stays at four and the
charge rises to four. The dispatcher calls 0x2cd808 with the
opcode record, nil data and original engine. Its link points
to dispatchOpcode +2760. Both input items remain intact.
The proof stops before fetching the first handler instruction.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigDispatch`.

[RV64.EngineWitness.KeyHash.equalFinished](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualFinished.lean)
checks the dispatcher and executeOpcode returns to Step +214.
If the digest differs, Step, the loop and Execute return the linked
error table and the copied error 21 with the complete message to
the caller at 0x5000. If it matches, the depth and end tests lead to
a new Step. Its cursor is 24, its opcode index is four, and three
operations have been charged. Both unlocking items remain. The byte
at that cursor is 0xac. This proof stops before executing CHECKSIG.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualFinished`.

[RV64.EngineWitness.KeyHash.equalVerified](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualVerified.lean)
returns to dispatch +1632 with both unlocking items. A match returns
nil. On mismatch the concrete string service copies the two received
fragments into window 6. The checked stores pass code 21 and the string
header to convT. The existing conversion service reuses the old DropN
window 5 and preserves the 21 bytes of `OP_EQUALVERIFY failed`. The string and
conversion services also spill x11/x13 and x10/x11, respectively,
into the caller frame. The two lower stacks may vary independently.
Both linked epilogues return the interface table and copied object pointer.
This result stops before dispatch propagates the error or proceeds to
the next opcode.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualVerified`.

[RV64.EngineWitness.KeyHash.equalDecision](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualDecision.lean)
checks abstractVerify's actual PopBool return, preserving both
unlocking items. A match returns a nil error to the dispatcher at
+1632. A mismatch follows the linked opcode record to a concatstring2
call with the two mapped fragments of `OP_EQUALVERIFY failed`. The
interface table is linked and the size word at its error descriptor
is fixture data. This checkpoint precedes the string response.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualDecision`.

[RV64.EngineWitness.KeyHash.equalPlaced](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualPlaced.lean)
takes both branches from the actual comparison bit. A match calls
runtime.newobject for the linked one-byte array. The modeled reply
returns a fresh zeroed byte, then the client writes one. A mismatch
uses a nil slice without that allocation. Both paths store the result
above the signature and public key, then return a nil error to
opcodeEqualVerify +54, before verification of the new top item.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualPlaced`.

[RV64.EngineWitness.KeyHash.equalCompared](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualCompared.lean)
checks the two guarded prologues, both nipN calls and returns,
and the linked runtime.memequal call and return. At opcodeEqual
+108 the comparison bit is one exactly when the selected key's
HASH160 equals the locking commitment. The stack is two items deep.
The Boolean push and verification branch follow this checkpoint.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualCompared`.

[RV64.EngineWitness.KeyHash.equalLoaded](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualLoaded.lean)
installs the comparison, handlers, two static message fragments,
one-byte array type and runtime entry points in the same ordered
fixture as the hash routines. Each permitted sequence of primitive
responses reaches OP_EQUALVERIFY with those mappings intact. This
checks the layout and the handler entry, before the first pop.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualLoaded`.

[RV64.EngineWitness.KeyHash.equalDispatch](../../BtcLean/Impl/ISA/RV64/EngineWitnessEqualDispatch.lean)
checks the depth-four return, reenters Step at cursor 23 and
consumes OP_EQUALVERIFY. The charged opcode follows the enabled
135 through 140 branch. The actual dispatcher call passes the
record and receiver to opcodeEqualVerify with link +1632, charge
three and both live twenty-byte operands. Their equality is
equivalent to HASH160 of the selected key matching the locking
hash. This result stops before any handler instruction.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessEqualDispatch`.

[RV64.EngineWitness.KeyHash.keyHashPushed](../../BtcLean/Impl/ISA/RV64/EngineWitnessKeyHashPushed.lean)
uses [hashReady](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashReady.lean)
to check the stack limit and call Step at byte two. The actual direct
push installs the locking script's twenty-byte slice with capacity
twenty-two. The signature, key and computed HASH160 remain below it.
Step resumes at +214 with a four-item stack, cursor 23, opcode index
two and charge two. OP_EQUALVERIFY and OP_CHECKSIG remain. No equality
or spend verdict is assumed or proved.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashPushed`.

[RV64.EngineWitness.KeyHash.baseVerifierHolding](../../BtcLean/Impl/ISA/RV64/EngineWitnessLockedVerifier.lean)
follows the commitment push, both comparison pops and the checked
EQUALVERIFY success return. The next Step charges CHECKSIG. The
legacy constructor receives the same engine after the final two
pops, with the original transaction fields, both script headers,
locking index one and a zero separator. It stops before parsing.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessLockedVerifier`.

[RV64.EngineWitness.KeyHash.hashStepHolding](../../BtcLean/Impl/ISA/RV64/EngineWitnessLockedHash.lean)
uses the installed transaction and script segments. It follows the switch,
DUP and the charged HASH160 dispatch to the checked return at Step+214.
For every permitted scratch image at each of the three digest services,
the reached engine retains its constructor's transaction fields, both
script headers and the locking script's reset separator. The three services
still model the digest primitives. This check stops before the depth test.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessLockedHash`.

[RV64.EngineWitness.KeyHash.hashStep](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashStep.lean)
checks three RV64 returns after the HASH160 stack stores.
The handler returns to dispatchOpcode +2710, the dispatcher to
executeOpcode +690 and the latter to Step +214. The error is
nil. The cursor is two, the opcode index is still one and the
charge is two. The active tokenizer, links and all three stack
items survive. The proof stops before the next stack limit check.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessHashStep`.

[RV64.EngineWitness.KeyHash.hashPublished](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashPublished.lean)
checks the RV64 handler from +94 to +394. It copies the twenty
HASH160 bytes to the allocated object, checks stack capacity and
the disabled write barrier, and writes the depth and three slice
fields. The two scriptSig items survive with their original bytes.
The top points to the hash of the second item and has length and
capacity twenty. The three primitive responses remain explicit.
This result stops immediately after the last store.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessHashPublished`.

[RV64.EngineWitness.KeyHash.hashReturned](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashResult.lean)
checks the RV64 copies that follow the Sum service. Ripemd160
returns to Hash160 +222, and Hash160 copies all twenty digest
bytes twice before returning to opcodeHash160 +94. The result at
SP +8 agrees with Lean HASH160 on the second unlocking push.
The original engine, both saved caller links and both operands
survive each of the three modeled primitive calls. This result
ends before the handler copies those bytes to the allocated object.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessHashResult`.

[RV64.EngineWitness.KeyHash.ripemdSumReply](../../BtcLean/Impl/ISA/RV64/EngineWitnessSumResult.lean)
checks the linked RV64 caller from Ripemd160 +254 to Sum at
`0x2b3ab8`. The modeled Sum response computes RIPEMD-160 from
the receiver's 32 pending bytes. It spills x11, x12 and x13 at
SP +16, +24 and +32 and permits arbitrary lower stack contents.
At Ripemd160 +346 the returned slice contains the twenty bytes
of RIPEMD-160 of SHA-256 of the selected key. The primitive
implementation is outside this proof.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessSumResult`.

[RV64.EngineWitness.KeyHash.ripemdWriteReply](../../BtcLean/Impl/ISA/RV64/EngineWitnessWriteResult.lean)
models Write on the RV64 receiver and 32-byte input slice reached
from the selected public key. It buffers the SHA-256 digest and
sets both counters to 32. The reply returns 32 and a nil error
at Ripemd160 +254, with x10, x11 and x12 spilled at SP +8, +16
and +24. Lower stack contents can vary independently at both
primitive calls. This proof treats Write as an explicit service.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessWriteResult`.

[RV64.EngineWitness.KeyHash.ripemdWriteEntry](../../BtcLean/Impl/ISA/RV64/EngineWitnessRipemdEntry.lean)
checks the RV64 Ripemd160 prologue, twenty output byte clears and
thirteen doubleword stores across the 104-byte receiver. The wrapper
installs all five RIPEMD-160 initial words and clears both counters.
The call to Write at `0x2b3970` sets the link to Ripemd160 +254.
The method receives the 32-byte SHA-256 digest of the selected key.
This proof stops at Write entry.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessRipemdEntry`.

[RV64.EngineWitness.KeyHash.ripemd](../../BtcLean/Impl/ISA/RV64/EngineWitnessRipemd.lean)
The linked RV64 Hash160 loop copies the 32-byte SHA-256 result in
four iterations. Each checked load and store preserves the original
byte even when its high bit is set. The call to Ripemd160 passes
the copy in a slice of length and capacity 32 and links back to
Hash160 +222. The digest fixture also maps both RIPEMD methods.
This proof stops before the first instruction of Ripemd160.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessRipemd`.

[RV64.EngineWitness.KeyHash.sha256Reply](../../BtcLean/Impl/ISA/RV64/EngineWitnessShaResult.lean)
uses the [primitive model](../../BtcLean/Impl/ISA/ShaReply.lean)
on the slice received by crypto/sha256.Sum256. The result fills
SP +8 through +39. The pointer, length and capacity occupy the
words at +40, +48 and +56. The reply may overwrite all stack bytes
from `0x7000` up to SP. The saved link at SP stays intact. For
every permitted response the caller resumes at Hash160 +128 with
the original two stack items and the exact SHA-256 digest of the
key. The concrete service also clobbers volatile registers. This
proof assumes the primitive's behavior at its entry and leaves
the linked SHA-256 implementation outside its scope.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessShaResult`.

[RV64.EngineWitness.KeyHash.sha256](../../BtcLean/Impl/ISA/RV64/EngineWitnessShaEntry.lean)
follows the linked Hash160 guard and 120-byte frame allocation.
Twenty checked stores clear the caller's stack return area before
the call to the [SHA-256 trampoline](../../BtcLean/Impl/ISA/RV64/ExecuteShaCall.lean).
It reaches crypto/sha256.Sum256 at `0x13ebd0` with the link back to
Hash160 +128. The callee sees every input byte in the original key
slice, with writable space for a 32-byte result at SP +8. Both
original stack entries survive and the 20-byte heap object remains
zero. This proof stops at the primitive's entry.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessShaEntry`.

[RV64.EngineWitness.KeyHash.hash](../../BtcLean/Impl/ISA/RV64/EngineWitnessDigestEntry.lean)
starts with the selected transaction and both hash images installed.
The [pinned type](../../BtcLean/Impl/ISA/Digest.lean) names a 20-byte
array with the mapped byte element type. At the reached newobject PC
the deterministic reply checks the +82 link and type argument, zeroes
twenty fresh bytes and returns their address. The caller saves that
pointer and reaches scriptcrypto.Hash160 at `0x2c0088` with link
opcodeHash160 +94. The incoming slice still reads every byte of the
second push and both original stack items survive. The proof ends
before the first hash instruction.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessDigestEntry`.

[RV64.EngineWitness.KeyHash.request](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashRequest.lean)
continues the mapped caller through [nipN](../../BtcLean/Impl/ISA/RV64/ExecuteHashPop.lean)
and the [allocation call](../../BtcLean/Impl/ISA/RV64/ExecuteHashAllocate.lean).
The pop returns to opcodeHash160 +60. The main stack now holds the
signature and the original key. The handler saves the duplicate's
pointer, length and capacity, and reading the saved pointer recovers
each key byte. The linked trampoline reaches runtime.newobject at
`0x29c90` with link opcodeHash160 +82 and argument `0x4a8940`.
The proof stops before the descriptor is read, the runtime replies
or the client computes a digest.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessHashRequest`.

[RV64.EngineWitness.KeyHash.mapped](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashMapped.lean)
uses a [separate layout](../../BtcLean/Impl/ISA/RV64/EngineWitnessHashLayout.lean)
that inserts the linked opcodeHash160 text between NewEngine and
dispatchOpcode. Both layouts use `reachOn` for the constructor,
script switch and OP_DUP. The extended layout preserves all 418
executable bytes at `0x2cd460` and all three stack slots up to the
call. The proof stops before the handler executes.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessHashMapped`.

[RV64.EngineWitness.KeyHash.dispatch](../../BtcLean/Impl/ISA/RV64/EngineWitnessKeyHashDispatch.lean)
takes the next [Step](../../BtcLean/Impl/ISA/RV64/ExecuteHashStep.lean)
of the same two-push P2PKH caller. The dispatcher rereads opcode
169 and calls opcodeHash160 at `0x2cd460`. Its return link points to
dispatchOpcode +2710. The handler receives the opcode record, a
nil immediate slice and the original engine. The tokenizer cursor
and charge are two. The opcode index remains one and the main
stack still holds the three original slices. Execution stops
before the handler's first instruction.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashDispatch`.

[RV64.EngineWitness.KeyHash.selectedBytes](../../BtcLean/Impl/ISA/RV64/EngineWitnessKeyHash.lean)
loads the two scripts of a selected input among at most 2²¹. The
zero-flag caller starts NewEngine with the P2PKH locking program
and a scriptSig containing two pushes of 1 to 520 bytes each.
The existing allocation and conversion service supplies the replies.
After OP_DUP, Execute calls Step at locking byte one. The two top
headers reference the second unlocking payload and the lower slot
retains the first. Both the opcode index and charge are one. The
next byte is OP_HASH160. This claim stops before hashing and
signature verification.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessKeyHash`.

[RV64.EngineWitness.Dup.agrees](../../BtcLean/Impl/ISA/RV64/EngineWitnessDup.lean)
instantiates the [complete OP_DUP return](../../BtcLean/Impl/ISA/RV64/ExecuteDupSpend.lean).
The selected scriptSig pushes one nonempty payload of up to 520 bytes.
The scriptPubKey is the single byte 0x76. The zero-flag caller reads
the copied slot, leaves depth one and returns nil or ErrEvalFalse
according to the payload, including all encodings of negative zero.
The independent check requires witness checking off or an empty
selected witness. The caller represents the selected slot in an
array of at most 2²¹ inputs and uses the existing deterministic
allocation and conversion responses. The
[fixture](../../BtcLean/Impl/ISA/RV64/EngineWitnessDupMemory.lean)
maps the pinned DupN image between DropN and Next while preserving
the original two-push fixture.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessDup`.

[RV64.Execute.returns_pushSequence](../../BtcLean/Impl/ISA/RV64/ExecutePushSpend.lean)
binds the linked constructor and Execute to the independent Script
verdict. With WITNESS off and an empty unlocking script, the final
pop selects the last item, checks its bytes for zero or negative
zero and leaves one fewer item. A false top returns ErrEvalFalse.
The proof assumes the represented engine layout and the explicit
allocation and error conversion contracts.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushSpend`.

[RV64.Execute.returns_payload](../../BtcLean/Impl/ISA/RV64/ExecutePayloadSpend.lean)
proves both btcd returns for the selected empty scriptSig and a
single locking push of one to 520 bytes. The proof takes the same
machine flags and witness restriction as the x86-64 proof. It uses
the checked Boolean to choose between success and ErrEvalFalse.
Only the latter requests the second error conversion.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePayloadSpend`.

[RV64.Execute.FirstPush.observed](../../BtcLean/Impl/ISA/RV64/ExecutePayloadObserve.lean)
checks the stack depth, script boundary and DropN after one data
push. The ordinal is one even for a multibyte push. The byte cursor
reaches the script length. After nipN the linked PopBool loop tests
the same bytes as Script.castToBool, including a final 0x80 after
zeroes. The preceding ignored DropN error conversion is explicit.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePayloadObserve`.

[RV64.Execute.PushAfter.condition](../../BtcLean/Impl/ISA/RV64/ExecutePushFinish.lean)
follows the last push of the locking script through the depth
check, DropN on the empty alternate stack, Step return and call
to CheckErrorCondition. The conversion contract preserves
all occupied stack slots. The loop also carries the engine
flags and script selection through the intervening dispatches.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushFinish`.

[RV64.Execute.executePushSequence](../../BtcLean/Impl/ISA/RV64/ExecutePushSequence.lean)
starts Execute with a returned engine. The first selected script
can be the unlocking or the locking script. It must contain one
to 1,000 nonempty pushes within 10,000 bytes. The loop checks
the intermediate Step returns and protects all earlier stack
items. The last push leaves the cursor at the end of the script
and the operation count unchanged. The proof stops before the
final stack limit test at Step offset 214.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushSequence`.

[RV64.Execute.FirstPush.secondPush](../../BtcLean/Impl/ISA/RV64/ExecuteSecondPush.lean)
checks two pushes on the first script selected by the constructor.
After the first push, Step checks the stack limit and returns
with another token to read. Execute calls Step again with the
saved cursor. The second push preserves the first stack slot and
the script bytes it references. The proof ends at Step offset
214 before the next depth check, allowing a remaining suffix.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSecondPush`.

[RV64.Execute.newEngineFirstPush](../../BtcLean/Impl/ISA/RV64/ExecutePushEntry.lean)
starts before NewEngine parses either script. With WITNESS off
and P2SH disabled or the template absent, the constructor makes
four allocation requests. Execute reads a direct or prefixed push
from the first nonempty script. The proof keeps the saved caller
slots and follows both opcode returns to Step at offset 214.
The entire allocated main stack must lie outside the execution
frame. The depth check and spend verdict come later.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePushEntry`.

[ExecuteInvoke](../../BtcLean/Impl/ISA/RV64/ExecuteInvoke.lean)
reuses the caller stack and supplies a new link for Execute. The three
execution symbols must be live at constructor entry. The proof reaches
Next on the returned engine with the earlier guard, stack permissions and
object separation. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteInvoke`.

[ExecuteNext](../../BtcLean/Impl/ISA/RV64/ExecuteNext.lean) checks
the first token against the original locking script, using the live
tables and a width-one opcode. Step passes the returned record to
executeOpcode. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNext`.

[ExecuteOpcode](../../BtcLean/Impl/ISA/RV64/ExecuteOpcode.lean)
connects Execute, the loop, Step and the first Next return under the
empty scriptSig and width-one locking-script assumptions. The callee
receives the linked record for the first byte and a nil payload. The
proof stops before opcode execution. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteOpcode`.

[ExecuteChecks](../../BtcLean/Impl/ISA/RV64/ExecuteChecks.lean)
checks the actual opcode byte loads, disabled and reserved opcode tests,
operation count and empty payload paths. For a first byte at most
`0x60` (OP_16), the caller reaches dispatchOpcode with an empty
conditional stack, nil Taproot context and minimal-data checks off.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteChecks`.

[ExecuteContext](../../BtcLean/Impl/ISA/RV64/ExecuteContext.lean)
locates the opcode frame inside the earlier parser frame. The constructor
supplies the initial engine fields. Read permission over the records
covers the byte executeOpcode reads at the start of each record. Replay
with `lake build BtcLean.Impl.ISA.RV64.ExecuteContext`.

[ExecuteDispatch](../../BtcLean/Impl/ISA/RV64/ExecuteDispatch.lean)
follows the first record and the empty payload from the returned engine
through the opcode checks. The unlocking script is empty. The locking
script has 1 to 10,000 bytes, every opcode has width one and the first
byte is at most `0x60` (OP_16). The proof requires the linked opcode
method to be loaded and the record array to be readable. It stops before
dispatchOpcode executes the selected action. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteDispatch`.

[ExecuteZeroEntry](../../BtcLean/Impl/ISA/RV64/ExecuteZeroEntry.lean)
checks the dispatcher prologue and the OP_0 comparisons. The empty
main stack has capacity 1003 so the push skips growslice. Its storage
still has arbitrary contents at this point. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteZeroEntry`.

[ExecuteZeroPush](../../BtcLean/Impl/ISA/RV64/ExecuteZeroPush.lean)
checks the length store and all three slice words with the write
barrier disabled. The dispatcher and opcode method each return through
a decoded RET and restore their caller's stack pointer. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteZeroPush`.

[ExecuteZeroCall](../../BtcLean/Impl/ISA/RV64/ExecuteZeroCall.lean)
follows the dispatcher from its initial stack guard to its return.
The push preserves the saved link. The final memory records each
prologue store and the effect on the main stack. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteZeroCall`.

[ExecuteZeroFrame](../../BtcLean/Impl/ISA/RV64/ExecuteZeroFrame.lean)
accounts for the extra 48 bytes below the parser frame. DispatchStack
requires access and separation for the dispatcher frame and argument
slots. The earlier guard comparison supplies the stack bound. Replay
with `lake build BtcLean.Impl.ISA.RV64.ExecuteZeroFrame`.

[ExecuteZero](../../BtcLean/Impl/ISA/RV64/ExecuteZero.lean)
connects the public Execute call on a returned engine to Step after
the first OP_0. The unlocking script is empty and the bounded locking
script starts with zero and contains only width-one opcodes. The
result preserves the live inputs and leaves one nil slice on the
main stack. Step still has to check its limits and finish the script.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteZero`.

[secondOpcode](../../BtcLean/Impl/ISA/RV64/ExecuteSecondToken.lean)
continues from the returned engine for 2 to 10,000 width-one bytes
beginning with OP_0 and an empty unlocking script. Step checks
the stack bound and returns to the loop. The second call to Next
reaches the opcode dispatch with cursor two, ordinal one, a nil
payload and the opcode record selected by the second byte.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteSecondToken`.

For OP_0 OP_NOP, [returns_zeroNop](../../BtcLean/Impl/ISA/RV64/ExecuteNopSpend.lean)
follows the RV64 dispatch into OP_NOP. It counts one operation
and leaves the nil item on the stack. After Step ignores the
DropN(0) conversion, Execute pops that item and returns error 10.
The proof checks both returns and the caller state, uses the
same four allocations and two error copies as OP_0 and concludes
with [scriptCheck_zeroNop](../../BtcLean/Impl/ISA/Spend/ZeroNop.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNopSpend`.

For one through 201 trailing OP_NOPs, [returns_zeroNops](../../BtcLean/Impl/ISA/RV64/ExecuteNops.lean)
checks the RV64 constructor and Execute return with the same
flag restrictions as on x86-64. The [constructor](../../BtcLean/Impl/ISA/RV64/EngineWidthOneHash.lean)
uses the leading OP_0 to exclude a P2SH match at length 23.
The [loop](../../BtcLean/Impl/ISA/RV64/ExecuteNopLoop.lean) preserves
the nil item on each nonterminal Step. At the upper bound the
last call advances the operation count from 200 to 201 and the
cursor to byte 202. The final rejection agrees with
[scriptCheck_zeroNops](../../BtcLean/Impl/ISA/Spend/ZeroNops.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNops`.

[ExecuteLimit](../../BtcLean/Impl/ISA/RV64/ExecuteLimit.lean)
checks the combined stack limit and the opcode index update. On
a one-byte script the cursor has reached the end. With a nil error
and no open conditionals, Step calls DropN with count zero. Replay
with `lake build BtcLean.Impl.ISA.RV64.ExecuteLimit`.

[ExecuteDrop](../../BtcLean/Impl/ISA/RV64/ExecuteDrop.lean)
derives the saved receiver, stack depths, cursor, length and counters
from the returned engine and linked stores for the one-byte OP_0
case. The checked trace reaches DropN with the alternate stack
address and count zero. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteDrop`.

[ExecuteDropBox](../../BtcLean/Impl/ISA/RV64/ExecuteDropBox.lean)
checks the linked DropN entry, its nonpositive-count branch, the
three error words and the trampoline to runtime.convT. The error
code is 28 and the string header points to 46 bytes at `0x5b0457`.
The continuation checks the saved link and returns the error
interface. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteDropBox`.

[ExecuteDropRuntime](../../BtcLean/Impl/ISA/RV64/ExecuteDropRuntime.lean)
reuses the constructor's convT contract. The helper must return a
fresh copy of three readable words, preserve protected memory, the
stack pointer and goroutine, and return to the link. The transition
requires the mapped, executable helper and the actual type argument.
The code and string header come from the instructions that invoke it.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteDropRuntime`.

[ExecuteDropped](../../BtcLean/Impl/ISA/RV64/ExecuteDropped.lean)
connects the returned engine to the instruction after DropN in Step
for an empty unlocking script and a single OP_0. The original parser
frame supplies all 56 bytes of the nested frame. The runtime protects
the link and original live set. Its contract must also cover any engine
and caller slots used after this point. This proves the intermediate
error return only. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteDropped`.

[ExecuteFinish](../../BtcLean/Impl/ISA/RV64/ExecuteFinish.lean)
checks the plain second script path after DropN for arbitrary error
registers. The code resets the per-script fields, advances the script
index to two and returns done to the execution loop. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteFinish`.

[ExecuteSaved](../../BtcLean/Impl/ISA/RV64/ExecuteSaved.lean)
checks the exact slots written by executeOpcode. One of those writes
lies in the Step argument area at offset 24. It misses Step's own
saved link. DropLive requires the conversion to preserve the engine,
first item, Step and caller slots, live inputs and DropN link. The
first item must also miss the nested stack. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteSaved`.

[ExecutePostDrop](../../BtcLean/Impl/ISA/RV64/ExecutePostDrop.lean)
proves that Step resumes on script index one of two with the P2SH
marker clear, no witness program, no Taproot context and a single
empty slice on the main stack. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePostDrop`.

[ExecuteCondition](../../BtcLean/Impl/ISA/RV64/ExecuteCondition.lean)
connects the single OP_0 call to CheckErrorCondition after the checked
Step return. The loop sets finalScript. The engine has finished both
scripts and the main stack holds one nil slice. The path includes
exactly one external conversion. It stops before the final stack
test. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteCondition`.

[ExecuteCheckEntry](../../BtcLean/Impl/ISA/RV64/ExecuteCheckEntry.lean)
checks the final script guard, script index and stack depth. For the
completed plain script, both CLEANSTACK branches reach PopBool when
the depth is one. The constructor theorem still requires CLEANSTACK
off. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteCheckEntry`.

[ExecuteNip](../../BtcLean/Impl/ISA/RV64/ExecuteNip.lean)
proves the linked call on a one-element stack, including the byte
probe, signed and unsigned bounds checks, all three header loads and
the length store. The slice contents are arbitrary. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNip`.

[ExecutePop](../../BtcLean/Impl/ISA/RV64/ExecutePop.lean)
follows the nested nipN return through the Boolean loop and the
PopBool return. At length zero the loop exits without touching the
payload. The 160-byte nested frame has a representable top address,
so the two guard checks can use the same lower bound. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePop`.

[ExecuteToPop](../../BtcLean/Impl/ISA/RV64/ExecuteToPop.lean)
derives the nested stack bounds from the previous Step frame.
The saved loop link is the only write before PopBool is called.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteToPop`.

[ExecuteObserve](../../BtcLean/Impl/ISA/RV64/ExecuteObserve.lean)
connects Execute for a single OP_0 to the return from PopBool.
The caller receives false and a nil error. The old Step frame covers
the condition, pop and removal frames. The proof stops before the
error checks and final error conversion. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteObserve`.

[ExecuteFalse](../../BtcLean/Impl/ISA/RV64/ExecuteFalse.lean)
checks the linked false branch, error stores, conversion stub and
the three returns. Error 10 refers to the 44-byte string at
`0x5ae763`. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteFalse`.

[ExecuteFalseFrame](../../BtcLean/Impl/ISA/RV64/ExecuteFalseFrame.lean)
proves that the condition, loop and wrapper links are present at the
second conversion. The main stack has depth zero and protected inputs
outside the constructor frame retain their original values. Replay
with `lake build BtcLean.Impl.ISA.RV64.ExecuteFalseFrame`.

[ExecuteFalseBox](../../BtcLean/Impl/ISA/RV64/ExecuteFalseBox.lean)
uses the same convT contract at a different stack pointer. RejectLive
protects the condition, loop and wrapper links, the engine and the
original live regions outside the constructor frame. The helper can
use the space reserved for its own spills. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteFalseBox`.

[ExecuteFalseReturn](../../BtcLean/Impl/ISA/RV64/ExecuteFalseReturn.lean)
checks the three returns through CheckErrorCondition, the loop and
Execute. The caller gets the same error table and payload. The two
conversion contracts preserve the live regions for their own calls.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteFalseReturn`.

[ExecuteZeroSpend](../../BtcLean/Impl/ISA/RV64/ExecuteZeroSpend.lean)
proves the linked RV64 btcd constructor and Execute verdict for a
selected empty scriptSig and a single OP_0. The machine requires
CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS off, sufficient
stack without relocation, the barrier off and successful runtime
responses for two object allocations, two slice allocations and two
error copies. The independent rule rejects for all flags and witnesses.
The entry relates the selected index, input count and script bytes
used by this path. Full transaction representation remains open.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteZeroSpend`.

[ExecutePositiveEntry](../../BtcLean/Impl/ISA/RV64/ExecutePositiveEntry.lean)
follows the comparisons on the byte loaded from the opcode record.
For bytes 81 through 96 the linked dispatch calls PushInt with the
main stack pointer and the corresponding number from 1 through 16.
The dispatcher returns a nil error after the call. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveEntry`.

[ExecuteNumberEntry](../../BtcLean/Impl/ISA/RV64/ExecuteNumberEntry.lean)
checks the PushInt prologue and the small positive branch. The
trampoline receives the linked byte descriptor, length zero and
capacity nine. The link and three saved words occupy the 120-byte
frame and the two argument slots above the caller link. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberEntry`.

[ExecuteNumberBytes](../../BtcLean/Impl/ISA/RV64/ExecuteNumberBytes.lean)
checks the loop and sign tests after the allocator returns. The
single stored byte is the magnitude. The stack append receives
length one and capacity nine. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberBytes`.

[ExecuteNumberPush](../../BtcLean/Impl/ISA/RV64/ExecuteNumberPush.lean)
checks the capacity test, the three slice stores with the barrier off
and the depth store. The linked epilogue retires a return to the saved
caller. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNumberPush`.

[ExecuteNumberCall](../../BtcLean/Impl/ISA/RV64/ExecuteNumberCall.lean)
checks the type descriptor at the linked makeslice entry. The response
must provide a nonnil nine-byte region separate from the frame and
protected data. It can overwrite the outgoing argument slots and
return arbitrary initial bytes. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberCall`.

[ExecuteNumberEncode](../../BtcLean/Impl/ISA/RV64/ExecuteNumberEncode.lean)
connects encoding to the first append from the makeslice return. The
buffer is fresh, so writing the byte preserves the stack header, link
and arguments. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberEncode`.

[ExecuteNumberReturn](../../BtcLean/Impl/ISA/RV64/ExecuteNumberReturn.lean)
connects encoding, the header stores and the PushInt return. The
resulting memory contains the byte, the corresponding slice and
a main stack of depth one. The linked epilogue restores the caller
link and stack. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberReturn`.

[ExecutePositiveCall](../../BtcLean/Impl/ISA/RV64/ExecutePositiveCall.lean)
loads the actual opcode record after the dispatcher's entry stores.
For a first OP_1 through OP_16 the caller reaches the linked PushInt
entry with the main stack and number. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveCall`.

[ExecuteNumberStack](../../BtcLean/Impl/ISA/RV64/ExecuteNumberStack.lean)
connects the PushInt entry and trampoline to the runtime request.
This path needs room at the dispatcher stack pointer for the deeper
call. Its local frame extends 120 bytes below that pointer. Replay
with `lake build BtcLean.Impl.ISA.RV64.ExecuteNumberStack`.

[ExecuteNumberLive](../../BtcLean/Impl/ISA/RV64/ExecuteNumberLive.lean)
checks the live ranges the allocator preserves. The suspended stack,
engine, main item slot and the caller's other live bytes remain intact.
The saved magnitude, receiver and link survive without protecting
runtime spill slots. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberLive`.

[ExecuteNumberResult](../../BtcLean/Impl/ISA/RV64/ExecuteNumberResult.lean)
uses one successful, nonrelocating makeslice response. The linked trace
starts at Execute on the returned engine, passes through the first
token and both opcode calls, and returns from PushInt to the dispatcher.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNumberResult`.

[ExecutePositiveFrame](../../BtcLean/Impl/ISA/RV64/ExecutePositiveFrame.lean)
checks the slots used by the dispatcher and opcode epilogues. The
allocator, the two argument stores and the stack append preserve
both saved links. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveFrame`.

[ExecutePositive](../../BtcLean/Impl/ISA/RV64/ExecutePositive.lean)
connects public Execute to the Step continuation for a single positive
constant on the returned engine. Both opcode methods return nil. The
proof reads the item length, capacity, pointer and byte after the two
returns. The remaining Step and final condition checks determine the
spend verdict. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePositive`.

[ExecutePositiveState](../../BtcLean/Impl/ISA/RV64/ExecutePositiveState.lean)
recovers the caller slots and engine fields needed for the end of
the script. The payload allocation misses the suspended stack frames.
Replay with `lake build BtcLean.Impl.ISA.RV64.ExecutePositiveState`.

[ExecutePositiveDrop](../../BtcLean/Impl/ISA/RV64/ExecutePositiveDrop.lean)
proves the positive push passes Step's stack and script-end checks.
DropN on the empty alternate stack returns error 28 to Step after
one conversion. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveDrop`.

[ExecutePositiveData](../../BtcLean/Impl/ISA/RV64/ExecutePositiveData.lean)
tracks the payload across the second call. The allocator kept the
suspended frames live, so the payload misses the later DropN frame.
The conversion must keep the payload live as well. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveData`.

[ExecutePositiveFinish](../../BtcLean/Impl/ISA/RV64/ExecutePositiveFinish.lean)
checks the script index increment and the Step return. The loop
reloads the engine and enters the final condition check with the
encoded byte still live. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveFinish`.

[ExecutePositiveCondition](../../BtcLean/Impl/ISA/RV64/ExecutePositiveCondition.lean)
connects Execute to CheckErrorCondition on the returned engine. Both
runtime calls have checked requests and separate protected ranges.
The links, receiver and one-byte stack item are available to the
final check. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveCondition`.

[ExecutePopPositive](../../BtcLean/Impl/ISA/RV64/ExecutePopPositive.lean)
checks the linked pop and Boolean conversion on any single byte other
than 0 and 128. Both the payload read and saved links use the stated
permissions. The true branch returns nil to the loop. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePopPositive`.

[ExecuteObservePositive](../../BtcLean/Impl/ISA/RV64/ExecuteObservePositive.lean)
connects the final condition entry, PopBool and nipN to the single-byte
read. The returned Boolean is true, the error is nil and the depth
has been decremented. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteObservePositive`.

[ExecutePositiveReturn](../../BtcLean/Impl/ISA/RV64/ExecutePositiveReturn.lean)
proves the three returns after a true Boolean. The two nil words
reach the original caller with its stack pointer, goroutine and
live inputs outside the constructor frame restored. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveReturn`.

[ExecutePositiveSpend](../../BtcLean/Impl/ISA/RV64/ExecutePositiveSpend.lean)
proves the RV64 btcd acceptance for an empty scriptSig and a single
OP_1 through OP_16 in the selected locking script. The observed result
is the nil interface returned by Execute. The specification accepts
with witness checking off or an empty witness. The machine requires
CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS off, the barrier off
and sufficient stack without relocation. The six runtime responses
cover two objects, two stack arrays, a byte array and one error copy.
The selected input index, transaction input count and script bytes
are bound on this path. Full transaction representation and general
Script agreement remain open. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecutePositiveSpend`.

[ExecuteNumberSuffix](../../BtcLean/Impl/ISA/RV64/ExecuteNumberSuffix.lean)
follows the same two RV64 entry points with up to 201 trailing
OP_NOPs. The first dispatch uses the full locking script length.
Each subsequent iteration advances the tokenizer and increments
the operation count. The stack entry still points to the original
number after the final error copy. PopBool reads that byte and
Execute returns a nil error interface. The single-number machine
and witness restrictions above still apply. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteNumberSuffix`.

[RV64.Execute.returns_zeroOverLimit](../../BtcLean/Impl/ISA/RV64/ExecuteOverLimit.lean)
checks an empty scriptSig and OP_0 followed by 202 OP_NOPs.
The last Next consumes byte 203. The engine counts operation 202
and prepares error 15 before dispatch. A single convT response
copies the three-word error. The checked returns preserve the
stack depth of one and the original caller frame. There is no
DropN or final Boolean test on this path. Replay with
`lake build BtcLean.Impl.ISA.RV64.ExecuteOverLimit`.

[ExecuteNumberOverLimit](../../BtcLean/Impl/ISA/RV64/ExecuteNumberOverLimit.lean)
follows an initial OP_1 through OP_16 through PushInt and the
first 201 NOPs. The next OP_NOP fails before its handler runs.
The proof keeps the payload allocation and error copy explicit.
The engine returns error 15 with the original number still on the
stack. Replay with `lake build BtcLean.Impl.ISA.RV64.ExecuteNumberOverLimit`.

[EngineCheck](EngineCheck.lean) runs the linked NewEngine and Execute
entry points on OP_0 and OP_1 through OP_16 on RV64 and x86-64.
It selects each of three inputs with P2SH off and on, for 102 cases
per binary. Six more cases per binary run OP_0 OP_NOP and check
for the false-stack error after two tokens. Every Execute case
checks the final byte offset, opcode ordinal and linked record
pointer. This distinguishes OP_0 OP_NOP from an early return
after OP_0 with the same error. The selected scriptSig is empty.
The other two are one byte long. The opcode pointer is initialized
and the write barrier is disabled. This is a finite replay. The
general constructor and Execute proofs remain open.

Two more cases per target select input one with P2SH enabled
and put 22 or 201 OP_NOPs after OP_0. The first script has the
template length and the second reaches the operation limit.
After every opcode and before Step advances the engine index,
EngineCheck reads that index, the operation count, the tokenizer
cursor, ordinal, opcode pointer and error slot. The checks include
the six one-NOP cases. The [RV64](../../BtcLean/Impl/ISA/RV64/Replay.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/Replay.lean) write maps
restart from the full memory at each runtime response.

The same Step checks run on OP_1, OP_9 and OP_16 followed by
3, 22 and 201 OP_NOPs respectively. EngineCheck checks the main
stack entry and the byte it points to at each step. Both targets
return a nil error interface after consuming the last byte.

EngineCheck also runs OP_0 and OP_16 followed by exactly 202 OP_NOPs.
It checks the count, index and ordinal at 202, the cursor at 203,
the original stack item and the error code and message on both
sides of convT. The OP_0 case takes five runtime calls and OP_16
takes six.

With WITNESS and P2SH enabled, each binary runs 18 more cases.
EngineCheck selects each of three inputs in turn. The selected
input has no witness or a witness with one empty element. The
other two inputs have the opposite witness state. For OP_1 with
zero, three or 22 following OP_NOPs, the replay checks the bit
passed to buildWitnessProgram. On rejection it checks error 63
and all 40 message bytes before and after the runtime copy. With
an empty witness the constructor succeeds and Execute accepts.

For each input and both P2SH settings, the constructor also sees
a matching template and three nonmatches. Each nonmatch changes
one of the three bytes compared by the linked test. The length-19
push leaves an OP_0, so that script still parses. The replay checks
both slice headers and payloads, both stacks and the P2SH marker at
engine offset 82. Only the three enabled matches per binary set it.
These 24 cases per target stop at the constructor return.

Six more cases per target use active P2SH and select each of the
three inputs twice. Both unlocking scripts push an OP_NOP byte as
data. A second OP_NOP stops the first scan before a truncated
PUSHDATA2. The second script omits that opcode, so the scanner
reaches the malformed push. EngineCheck checks the four strings
passed to concatstring4 and the error 27 copy on that path. Both
cases return a nil engine and error 48 with the 35-byte message
`pay to script hash is not push only`. The paths take two and four
runtime calls respectively, including the engine allocation.

[RV64.EngineWitness.agrees](../../BtcLean/Impl/ISA/RV64/EngineWitnessAgreement.lean)
gives one closed instance of the positive path. The first of
[three inputs](../../BtcLean/Impl/ISA/Spend/PositiveExample.lean)
has an empty scriptSig and spends OP_1. All flags are off. Lean
constructs the initial memory, registers, permissions and runtime
responses, then checks that the linked run and `scriptCheck` accept.
The machine reads the count, index and selected scripts. This example
does not encode the entire transaction into Go objects.

The responder supplies disjoint zeroed storage and copies the three
words passed to the conversion. It models these runtime calls.
[dropReadbacks](../../BtcLean/Impl/ISA/RV64/EngineWitnessPositive.lean)
checks the descriptor size and all 46 message bytes at the reached
conversion. The fixture supplies those two intervals separately from
the generated symbols. EngineCheck compares all populated intervals
and the 32 initial registers with the replay initialized from the
pinned ELF. Bytes outside these intervals need not match.
Replay the proof with
`lake build BtcLean.Impl.ISA.RV64.EngineWitnessAgreement`.

[X86.EngineWitness.agrees](../../BtcLean/Impl/ISA/X86/EngineWitnessPositive.lean)
binds the same count, index and two scripts to the pinned x86-64
layout. The model uses a stacked return address and preserves RBP,
the goroutine pointer, FS base and both halves of XMM15. The modeled
conversion sees the 24-byte descriptor size at `0xa42ec0` and the
46-byte message at `0xad7d6f`. EngineCheck compares all populated
intervals and register slots 0 through 47 on this target as well.
Replay with `lake build BtcLean.Impl.ISA.X86.EngineWitnessPositive`.

The [OP_0 OP_NOP example](../../BtcLean/Impl/ISA/Spend/ZeroNopExample.lean)
keeps index zero and all flags off. [RV64](../../BtcLean/Impl/ISA/RV64/EngineWitnessZeroReadback.lean)
and [x86-64](../../BtcLean/Impl/ISA/X86/EngineWitnessZeroReadback.lean)
each supply a concrete entry state and modeled runtime replies.
The `agrees` theorems prove rejection. The `readbacks` theorems
check the two 24-byte descriptors at their conversion calls. Step
ignores error 28 with a 46-byte message. Execute returns error 10
with a 44-byte message. The fixtures include the pointed-to bytes
and check them before the next allocation can reuse a destination.
Replay with `lake build BtcLean.Impl.ISA.RV64.EngineWitnessZeroReadback
BtcLean.Impl.ISA.X86.EngineWitnessZeroReadback`.

EngineCheck compares the initial register slots and every populated
memory interval for both the OP_1 and OP_0 OP_NOP proofs against
the replay state prepared from each pinned ELF. The rejection case
includes both message strings and the common error descriptor size.
These comparisons leave other memory unconstrained.

Three more cases per binary stop at the constructor return. Each
selects a different input with a nonempty scriptSig and checks the
original lengths and capacities in the two script headers and the
active tokenizer. The scripts contain direct pushes of 2 and 75 bytes
and all three PUSHDATA forms. Both multibyte lengths are unaligned.
The two-byte push contains two opcodes that would be malformed if
parsed as a separate script.

The replay supplies responses at `runtime.newobject`, `runtime.makeslice`
and `runtime.convT`. A truncated push also calls `runtime.concatstring4`.
Successful constructors check the types, lengths and capacities of
all four allocations. Every call to Execute
boxes error 28 from dropping zero elements from the alternate stack.
Step ignores that error. Positive constants also allocate a nine-byte
buffer and return success. OP_0 instead boxes the final error 10.
The replay checks both error messages. At both returns it checks
the stack pointer, the caller's saved word and the goroutine pointer.
On x86-64 it also checks the near return, saved RBP and both halves
of XMM15. Both targets share the type checks and postconditions.
Run
`lake env lean --run Verification/ISA/EngineCheck.lean "$cache"`.

### Core on two empty scripts

[EvalImages](../../BtcLean/Impl/ISA/EvalImages.lean) binds both
EvalScript bodies and the x86-64 cold code. SpendImages also binds
the empty witness, the five static guards on each target and the
guard acquire and release helpers. The zero-filled bytes in the ELF
specify initial storage. The checks below start after initialization.

Long RV64 runs issue thousands of stores. With functional memory
each instruction fetch can walk the entire history of writes.
[Replay](../../BtcLean/Impl/ISA/RV64/Replay.lean) keeps the latest
value at each written address until a runtime transition supplies
a new starting state. `Replay.next_eq` proves equality with one
architectural step for every state, including a failed decode.
Instruction fetch and data loads see the same bytes. The ordinary
symbolic proofs and their permission checks are unchanged.

[X86.Replay](../../BtcLean/Impl/ISA/X86/Replay.lean) uses the same
finite map approach. It computes the destination range, then reads
that range from the ordinary post-state. The projection proof checks
that bytes outside the range did not change. This includes vector
stores that touch two consecutive words. Decode failures, missing
flags and alignment faults produce the same result as `X86.step`.
Replay the proof with `lake build BtcLean.Impl.ISA.X86.Replay`.

[CoreSpendCheck](CoreSpendCheck.lean) runs from VerifyScript to its
actual RET with a nonzero stack guard and distinct saved registers.
The 48 cases per target vary the storage mode of each script, null
or supplied witness and error pointers, and three flag masks. Both
calls must enter the linked EvalScript. The caller must receive false
and error 2 if requested, with the stack and saved registers restored.
The empty x86-64 cases use only decoded operations.

CoreSpendCheck also runs both verifiers with OP_0 followed by
1, 22, 27, 28, 201 and 202 OP_NOPs. The 27 and 28 cases put the
locking script on opposite sides of the inline storage limit of
28 bytes. Each call must consume the expected allocation and
release, return false, preserve the caller registers and leave
the expected operation count in the retired interpreter frame.
Both targets report status 2 through 201 operations and status 6
at 202. The 202 case is a finite check outside the agreement
theorem. The two main loops use the verified replay maps and
restart from the returned state after each runtime call.

Both Core targets also run positive constants with 3, 22, 27,
28, 41, 201 and 202 OP_NOPs. These counts exercise both ends
of the witness size range, the P2SH length and both storage
layouts. OP_16 with 201 OP_NOPs succeeds. With one more OP_NOP
the verifier returns false with status 6. Each case checks
the count, saved registers and the original byte at release.

The RV64 executable imports `memset@GLIBC_2.27`. The checker finds
its jump slot in `.rela.plt` and extracts the corresponding 16-byte
stub from the executable segment. [Memset.arrives](../../BtcLean/Impl/ISA/RV64/Memset.lean)
proves that the stub reads this same relocated slot and jumps to its
resolved address with the caller's link and arguments intact. The
replay executes the stub four times, checking the destinations in
order, the zero byte and the 32-byte length. Only the resolved library
call receives a synthetic result. Lazy binding remains outside the check.

The [RV64 VerifyScript entry](../../BtcLean/Impl/ISA/RV64/VerifyStart.lean)
includes the call to the witness guard and both witness pointer cases.
With the policy flag SIGPUSHONLY off, the verifier writes the initial
error code if requested and clears both work vectors. At the first
call the destination is 217 bytes above the new stack pointer. The
proof checks all accesses through the jump to the stub and preserves
reads outside the reserved frames and optional error field.

The RV64 [memset contract](../../BtcLean/Impl/ISA/RV64/MemsetRuntime.lean)
applies at the resolved address. It requires a halfword-aligned entry
and link, a 16-byte aligned stack, a zero fill byte and 32 writable
bytes disjoint from the 1,744 bytes reserved below the stack pointer.
The response must return to the link with the original destination
in a0, the ABI registers preserved and all 32 bytes zero. It can
change caller-saved registers and use that scratch frame. There is
no assumption on the result of any Script operation.

[Verify.prepareSig and Verify.preparePk](../../BtcLean/Impl/ISA/RV64/VerifyPairs.lean)
each record two runtime responses in order. The first pair fills
offsets 217 and 258 relative to the verifier stack pointer. The
second fills offsets 345 and 386. Each proof checks the PLT transfers,
the stores between calls and all seven arguments at the respective
EvalScript entry. [Verify.both](../../BtcLean/Impl/ISA/RV64/VerifyCopy.lean)
connects both pairs through the linked interpreter and the P2SH stack
copy. The empty stack requires no allocation.

The RV64 [guard proof](../../BtcLean/Impl/ISA/RV64/Guard.lean) checks
the initialized path through the actual acquire helper. Sail also
checks the five instruction decodes on its two blocks. The full
read/write barrier has no visible effect on sequential ordinary RAM.
These checks make no claim about concurrent initialization.

The RV64 [entry proof](../../BtcLean/Impl/ISA/RV64/EvalGuards.lean)
checks fetches and data accesses from EvalScript through all four
calls to this helper. Given the mapped images, a writable aligned
frame, readable canary and initialized guards, execution reaches
offset 236 with the saved registers and interpreter arguments intact.
Each guard and the helper use the same relocation bias.

[Eval.returns_empty](../../BtcLean/Impl/ISA/RV64/EvalEmpty.lean)
extends the RV64 proof through the final compressed return. It takes
the initialized images above, a readable and writable stack, a live
canary, an aligned link and an empty base-version script. Both inline
and indirect storage are covered. The execution data fields and
optional error slot must be writable outside the frame and must
preserve both guard loads. The proof tracks their writes in program
order. With separate fields the caller reads an initialized code
separator position of minus one and success when requested.
This proof uses no external transition.

[Verify.returns_empty](../../BtcLean/Impl/ISA/RV64/VerifyEmpty.lean)
proves that the enclosing RV64 call returns false, reports error 2
when requested and agrees with `scriptCheck` on the selected empty
input. It assumes the pinned images, initialized statics, stack and
output permissions, the resolved fill contract above and SIGPUSHONLY
off. The verifier reads neither witness elements nor signature data.
Both P2SH choices and both storage choices for each script are covered.
The full machine path retires a checked return, restores the caller
and preserves reads outside the frames and optional error field.
The theorem is specific to two empty programs. It does not establish
a general flag encoding or a nonempty spend verdict.

The x86-64 [prefix check](../../BtcLean/Impl/ISA/X86/SpendDecode.lean)
decodes through the first VerifyScript RET. It checks the 184
instruction boundaries, including both evaluation calls, and reports
the six jumps beyond the prefix. MOVAPS requires sixteen-byte
alignment. The decoder recognizes the PXOR zero idiom only when both
register operands are the same.

Beyond the prefix, `verify_copy_registers` checks the MOVQ and
PUNPCKLQDQ at VerifyScript offsets 1345 and 1353. MOVQ clears the
upper 64 bits and PUNPCKLQDQ copies the low half of the source into
the upper half of the destination. The register-only forms preserve
memory and flags. The decoder tests cover independent register
extensions, aliasing, unsupported memory operands and truncated
encodings. Replay with `lake build BtcLean.Impl.ISA.X86.SpendDecode`.

[REP STOSQ](../../BtcLean/Impl/ISA/X86/RepStosq.lean) at x86-64
EvalScript+9537 decodes as `f3 48 ab`. The direction flag occupies
bit zero of slot 48, just beyond XMM15. The [SysV responder](../../BtcLean/Impl/ISA/X86/VerifyResponder.lean)
clears that bit on return for every incoming state. The executor
supports the forward case with a nonwrapping range. It rejects
DF set. A checked step requires all eight bytes per word to be
writable. Replay collects those same bytes from the successor.
Replay with `lake build BtcLean.Impl.ISA.X86.RepStosq`.

[Register-indexed BT](../../BtcLean/Impl/ISA/X86/BtReg.lean)
checks the 64-bit RDX and RAX form at EvalScript +608 and the
following SETB. Both registers are read before updating CF.
ZF retains its previous value when known. Conditions that depend
on undefined flags have no modeled result.
Replay with `lake build BtcLean.Impl.ISA.X86.BtReg`.

[Register CMOVE](../../BtcLean/Impl/ISA/X86/Cmove.lean)
checks the selector at EvalScript +17889. The decoder accepts opcode
0F 44 with REX.W and a register source. The existing conditional move
semantics leave flags and memory intact and use the incoming ZF.
Replay with `lake build BtcLean.Impl.ISA.X86.Cmove`.

[Frame pushes](../../BtcLean/Impl/ISA/X86/PushFrame.lean) cover FF B5
at EvalScript +13679 and +13693. The checked decoder accepts the unprefixed
RBP-relative form with a signed 32-bit displacement. Each push reads the
old source and writes the eight bytes below RSP, preserving flags even
when the ranges overlap.
Replay with `lake build BtcLean.Impl.ISA.X86.PushFrame`.

The [x86-64 word store](../../BtcLean/Impl/ISA/X86/StoreWord.lean)
at +681 in the signature builder uses both REX.R and REX.B.
The decoder keeps the earlier stack-relative form and accepts a
REX-extended 16-bit memory destination only with REX.W clear.
The checked write uses R12 and preserves flags.
Replay with `lake build BtcLean.Impl.ISA.X86.StoreWord`.

The [x86-64 register shift](../../BtcLean/Impl/ISA/X86/ShiftOne.lean)
at +485 halves ESI in the signature builder. Only unprefixed D1 /5
register operands decode here. The shift tracks the zero flag.
At +487 the linked ADD overwrites the flags before any branch.
Replay with `lake build BtcLean.Impl.ISA.X86.ShiftOne`.

[MOVDQA](../../BtcLean/Impl/ISA/X86/Movdqa.lean) covers the aligned
RIP-relative loads in Core's x86-64 hash constructors. The supported
encoding is `66 0f 6f` followed by a RIP-relative ModRM byte and a
signed displacement. The two SHA-256 loads address `0xc8a600` and
`0xc8a610`. The RIPEMD-160 load addresses `0xc89f60`. Each one reads
16 bytes into two XMM words and preserves the other registers.
A misaligned address has no modeled successor.
Replay with `lake build BtcLean.Impl.ISA.X86.Movdqa`.

[Verify.saveByte](../../BtcLean/Impl/ISA/X86/VerifyCopyReady.lean)
starts at the x86-64 return from the first successful EvalScript.
With P2SH enabled and a single one-byte element, Core requests 24
bytes for the saved vector and one byte for its payload. Both
allocator calls use the same stack word for their links, returning
to offsets 1302 and 1342. The proof checks the copy through offset
408 and preserves the original header, payload and protected caller
reads. Replay with `lake build BtcLean.Impl.ISA.X86.VerifyCopyReady`.

[Verify.reachSavedNumber](../../BtcLean/Impl/ISA/X86/VerifySavedCall.lean)
connects the linked x86-64 entry to the second EvalScript call.
The unlocking script is OP_1 through OP_16, P2SH is enabled and
SIGPUSHONLY is off. After the four allocations both copies hold
the exact Script number encoding. The verifier passes the main
stack to the interpreter and retains the copy. The proof establishes
the locking script and witness pointers at the call.

Replay with `lake build BtcLean.Impl.ISA.X86.VerifySavedCall`.
[CoreSpendCheck](CoreSpendCheck.lean) also replays 22 cases through
all four deletes and the return. These exercise empty and OP_NOP
locking scripts, optional status output and unexpected witnesses.

With an empty locking script, [Verify.decideSavedNumber](../../BtcLean/Impl/ISA/X86/VerifySavedDecision.lean)
checks the second interpreter return at offset 523, casts the
original byte to true and checks the P2SH and witness templates.
The linked verifier reaches offset 1035 for success or 1576 for
an unexpected witness. The [independent verdict](../../BtcLean/Impl/ISA/Spend/SavedEmpty.lean)
determines which branch it takes. Both stacks are still allocated.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySavedDecision`.

[Verify.returns_savedEmpty](../../BtcLean/Impl/ISA/X86/VerifySavedSpend.lean)
proves the full x86-64 return for this family, with CLEANSTACK and
SIGPUSHONLY disabled. The verifier reports status zero or 42 when
the caller supplied an error pointer. The four calls to sized delete
use links at 692, 725, 798 and 836. The allocator and delete contracts
provide separate storage and preserve the required live bytes. The
last RET restores the caller's registers, stack and FS base and returns
the independently computed verdict.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySavedSpend`.

[VerifySavedWitness.savedRun](../../BtcLean/Impl/ISA/X86/VerifySavedWitness.lean)
has no hypotheses. The [concrete spend](../../BtcLean/Impl/ISA/Spend/SavedExample.lean)
swaps the two scripts from the original OP_1 example. Input zero
pushes one and spends an empty script with only P2SH enabled.
The original memory image suffices when RDI and RSI are swapped.
The four allocations use 0x5500 through 0x5800 in steps of 0x100.
Core releases the saved payload and vector before the original pair.
The replay compares all register arguments and populated memory
intervals, checks the two copies and follows all eight calls to RET.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySavedWitness`.

The x86-64 [interpreter entry](../../BtcLean/Impl/ISA/X86/EvalGuards.lean)
checks the prologue through offset 166. The error pointer is the seventh
argument, eight bytes above the return address. The interpreter saves
six registers and the canary at FS+40 before reading the four guard
bytes. Nonzero initialized guards bypass the acquisition calls.

The [version check](../../BtcLean/Impl/ISA/X86/EvalVersion.lean)
saves a one-byte success result for the base interpreter and preserves
the saved pointer to the Script stack and flags.
[Eval.position](../../BtcLean/Impl/ISA/X86/EvalCursor.lean) checks
the exact initial cursor, current cursor and end for every length
through 10,000 bytes. An inline script stores at most 28 bytes.
An external script stores its length plus 29, so the linked unsigned
comparison allows a size word of 10,029. The empty cases use size
words zero and 29. Both paths check the alignment and
writability of each 16-byte MOVAPS store. They reach offset 886
with a null error pointer or offset 335 with an error slot.

[Eval.returns_empty](../../BtcLean/Impl/ISA/X86/EvalEmpty.lean) proves
success from the linked x86-64 entry through RET for the base version
(`R8D = 0`). With initialized statics, both empty paths retire
checked instructions without an external call. A supplied error slot
receives one and then zero. The
second store is in a separate block at offset 8094. Both paths
initialize the code separator position, skip vector destruction and
check the FS canary. The theorem assumes an aligned stack, readable
inputs and caller words, a canonical return PC and writable outputs
outside the interpreter frame. It specifies their writes in order.
The stronger `Returned.fields` result requires any error slot to be
separate from the two execution data fields.

[Verify.enter](../../BtcLean/Impl/ISA/X86/VerifyWitness.lean) checks
the initialized witness selection and passes the SIGPUSHONLY test
when bit 5 is clear. The [two call sites](../../BtcLean/Impl/ISA/X86/VerifyCalls.lean)
push return addresses at verifier offsets 324 and 523. Count stack
offsets from the bottom of the combined 2632-byte region. The child
interpreter uses bytes 0 through 1847. Its return word is at 1848
and the seventh argument at 1856. The verifier's own RSP is at 1872
before preparing each call. Execution data starts at 2176 and 2304.
The stack is 16-byte aligned at the bottom of each frame.

[Verify.both](../../BtcLean/Impl/ISA/X86/VerifyCopy.lean) composes
the two linked calls with both choices of the P2SH bit. The optional
copy sees equal begin and end pointers and skips allocation. Both
calls return true. The verifier regains control at offset 523 with
both vectors empty and its saved registers and inputs intact.

[Verify.returns_empty](../../BtcLean/Impl/ISA/X86/VerifyEmpty.lean)
proves the x86-64 rejection through the decoded RET. The linked
verifier checks the empty stack, writes error two if requested,
checks the canary and returns zero with the caller restored.
`Verify.loaded` extracts the prefix assumptions from a mapping of
the full verifier. The proof assumes the initialized statics, an
aligned writable stack, readable inputs and caller words, the TLS
canary, a canonical return PC and a separate optional error field.
SIGPUSHONLY is off. No external transition is needed.

### One-byte locking scripts on both Core targets

The [x86-64 responder](../../BtcLean/Impl/ISA/X86/VerifySequencePoolService.lean)
uses the same payload, header and reader slots as RV64.
[Supply](../../BtcLean/Impl/ISA/X86/VerifySequencePoolSupply.lean)
protects the private allocation count and the resolved memmove
slot against writes from the linked instructions.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySequencePoolInsert`.

The x86-64 [history](../../BtcLean/Impl/ISA/X86/VerifySequencePoolHistory.lean)
relates each reached reader and stack header to its allocation.
The [runtime](../../BtcLean/Impl/ISA/X86/VerifySequencePoolRuntime.lean)
uses that history to prove freshness, including when the reader
grows and the stack doubles. Sized delete leaves the bytes in
place and preserves the remaining objects.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime`.

[The x86-64 caller](../../BtcLean/Impl/ISA/X86/VerifySequencePoolMemory.lean)
installs the same prevector contents as RV64. With all flags
off, the nonnull witness argument is never dereferenced.
The [two entries](../../BtcLean/Impl/ISA/X86/VerifySequencePool.lean)
provide the script, code, stack and service replies on both
branches through depth 1,001.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySequencePool`.

The [witness projection](../../BtcLean/Impl/ISA/Core/SequenceWitness.lean)
uses equal or distinct vector cursors at `0x4900`. This
represents only emptiness. The nonempty case does not lay
out the actual witness payloads. The scripts in this theorem
are neither witness programs nor P2SH outputs.

The [x86-64 caller](../../BtcLean/Impl/ISA/X86/VerifySequencePoolWitness.lean)
sets the verifier flags to `0x801`. The witness header
preserves the script, guard, loader slots and heap.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySequencePoolWitness`.

The [x86-64 script switch](../../BtcLean/Impl/ISA/X86/VerifySplitEntry.lean)
executes the first push, skips the P2SH backup at zero flags and
checks the second call against the original locking bytes. Its
entry includes the saved frame, vector header and payload.
The locking script still has to run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySplitEntry`.

[X86.VerifySequenceExample.readbacks](../../BtcLean/Impl/ISA/X86/VerifySequenceExample.lean)
uses the general loop on the same five locking bytes. The checked
history fixes the second reader capacity and the new array.
The array begins at `0x9400` and ends at `0x9430`. The caller
returns to `0x5000` after all five deletes. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifySequenceExample`.

[X86.VerifyPairExample.readbacks](../../BtcLean/Impl/ISA/X86/VerifyPairExample.lean)
instantiates the x86-64 verifier on `01 00 4c 01 01`. The reader uses
`0x4900`. The two payloads at `0x5800` and `0x9600` survive the
move into the array at `0x9400`. The verifier releases both payloads
and that array before returning to `0x5000` with status zero.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPairExample`.

[X86.VerifyWitness.agrees](../../BtcLean/Impl/ISA/X86/VerifyWitnessAgreement.lean)
checks Core on the same OP_1 input with all flags off, inline
scripts and a non-null error output. The executable responder
supplies a one-byte allocation at `0x5500` and a vector at `0x5600`.
It checks the caller's links and delete arguments. The proof treats
`operator new` as a call to the model. The finite replay executes
its linked body up to the allocator call.
[scratch](../../BtcLean/Impl/ISA/X86/VerifyResponderRegions.lean)
checks that the two spill ranges written by that body are outside
the bytes required at the respective calls.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyWitnessAgreement`.

[SequencePool](../../BtcLean/Impl/ISA/Core/SequencePoolLayout.lean)
assigns each payload a 1,024-byte slot starting at `0x4000000`.
The [header array](../../BtcLean/Impl/ISA/Core/SequencePoolSpace.lean)
starts at `0x4200000 + 32 * capacity`. Doubling its capacity
leaves room for the old array's 24-byte headers. The
[reader](../../BtcLean/Impl/ISA/Core/SequencePoolReader.lean)
uses a separate interval indexed by capacity. The virtual
fallback for larger reader requests satisfies the library
contract. The supported scripts use only the first 520 sizes.
Replay with `lake build BtcLean.Impl.ISA.Core.SequencePoolSpace`.

The [OP_DUP service](../../BtcLean/Impl/ISA/RV64/VerifyDupPoolRuntime.lean)
uses the reader pool for the temporary after the unlocking reader
has been released. The [linked call](../../BtcLean/Impl/ISA/RV64/VerifyDupPool.lean)
returning to `EvalScript + 4672` identifies the allocation by its link
address. Both payloads and their two-slot array remain live
after the temporary is freed. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyDupPoolRuntime`.

The [RV64 two-script service](../../BtcLean/Impl/ISA/RV64/VerifySplitPoolRuntime.lean)
recovers the inherited allocation from the first interpreter.
Growth requests twice the occupied capacity. Only a spare
insertion needs the opcode count to match the occupied depth.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySplitPoolRuntime`.

The RV64 [responder](../../BtcLean/Impl/ISA/RV64/VerifySequencePoolService.lean)
selects the reader, array or payload pool by the linked
return address. It implements successful allocation, copying,
zero fill and sized delete as byte-memory transitions.
[Permissions](../../BtcLean/Impl/ISA/RV64/VerifySequencePoolLayout.lean)
protect its private index at `0x90000000` from client access
and limit instruction fetches to the thirty linked images in the
[allowlist](../../BtcLean/Impl/ISA/RV64/VerifySequencePoolImages.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySequencePoolSpace`.

The [history proof](../../BtcLean/Impl/ISA/RV64/VerifySequencePoolHistory.lean)
shows that the private index counts completed pushes. The
first header allocation resets it. A payload allocation advances
it once. The [runtime proof](../../BtcLean/Impl/ISA/RV64/VerifySequencePoolRuntime.lean)
bounds each reached request using the token prefix. It covers
the first excess insertion as well as ordinary returns. This
does not verify the host allocator or C++ object lifetimes.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime`.

[The caller](../../BtcLean/Impl/ISA/RV64/VerifySequenceFixtureMemory.lean)
installs the full locking script at `0x10000` and a pointer
in the prevector. The [four-byte length](../../BtcLean/Impl/ISA/Core/SequenceScript.lean)
includes the external storage bias of 29. At zero flags the
nonnull witness argument does not require a read of the
witness data. [Both entries](../../BtcLean/Impl/ISA/RV64/VerifySequenceFixtureEntry.lean)
use the same images, guard bytes and release responder.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySequenceFixtureEntry`.

The [RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifySequenceFixtureWitness.lean)
sets the verifier flags to `0x801`. The witness header
preserves the script, guard, loader slots and heap.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitness`.

For OP_DUP, [RV64 Core](../../BtcLean/Impl/ISA/RV64/VerifyDupFixture.lean)
uses the same two script regions. The first call pushes 1 to
520 bytes. The second runs the single byte `0x76`. The
[truth scan](../../BtcLean/Impl/ISA/RV64/VerifyDupFinish.lean)
sees the two equal stack items after that call. It reads the
copied bytes, including the sign bit of a negative zero.
With flags clear the verifier returns the selected input's
verdict. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyDupFixture`.

The [RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifySplitFixture.lean)
places the two selected scripts at `0x2100` and `0x10000`.
Its concrete services allocate the first item, relocate it
when the array grows, and release both payloads and the array.
The result requires no caller layout or service hypotheses.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySplitFixture`.

The [RV64 two-script return](../../BtcLean/Impl/ISA/RV64/VerifySplitSpend.lean)
uses the stack recovered at the second call, including the
original data allocation. The top-item test and release loop
return the selected verdict and preserve the caller. Each
script contains one complete nonempty data push. The proof
requires the linked layout and [services](../../BtcLean/Impl/ISA/RV64/VerifySplitResources.lean).
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySplitSpend`.

The [RV64 loader](../../BtcLean/Impl/ISA/RV64/VerifySequenceFixtureMemory.lean)
checks the complete segment at each linked address with `imageIndex`.
The memcmp slot points to the external service at `0x5200`.
The pinned Boolean symbols identify zero-fill storage. As an explicit
post-initialization condition the true object owns one byte containing
1 at `0x13000`, and the false object is empty. Static initialization
itself remains outside the checked call.

The [RV64 public examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubExamples.lean)
instantiate the same theorem twice. Both runs reach the five crypto
calls. Both return to 0x6200, with the caller's nonvolatile registers
restored. The signed input yields x10 one and status zero. The other
input yields x10 zero and status two after successful parsing. Replay
with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubExamples`.

The [RV64 public verdict](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubOutcome.lean)
joins the checked hash and signature results to the final return.
The scriptSig has two pushes and the locking script commits to the
matching key. The key parses, and both in-range DER fields occupy
32 bytes with nonzero leading bytes. The selected SINGLE output is
missing and all verification flags are clear.

With a true item the caller reads the linked byte, uses its original
P2SH selector and clears the status. With an empty item it reports
error two. The destructor frees exactly the live payloads and the
four-slot array on either path. `PublicSingle.witness` instantiates
the admitted crypto replies and returns the original caller's x10
and error word together with the restored register frame. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubOutcome`.

The [RV64 true result](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashTrueExit.lean)
starts with the byte in the interpreter frame. The two operand
deletions leave a four-slot array. With the comparison byte already
released, the interpreter can reuse its address for the one-byte
allocation. The service accepts only length one at the linked return
address +7526. The copy reads the linked true vector and stores one
in the resulting buffer.

The depth check sees one item and the cursor is at the end of the
locking script. The interpreter releases the reader, clears the error
word and returns to VerifyScript at +328. The true byte and its header
are still live at this point. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueExit`.

The [RV64 rejection after verification](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubInvalid.lean)
uses the same key as the signed input. Both parsers succeed. The
verification bit is zero and the signature checker releases its copy.
The helper returns success in x10 and writes zero at offset 202 in
the interpreter frame. CHECKSIG consumes both operands, leaves an
empty item and returns normally. VerifyScript then reports error two,
releases the array and returns zero with its saved registers restored.

`invalidVerified` covers every admitted reply for each faithful
representation. `invalidPublicReturn` instantiates the explicit example
layouts and supplies a run to the public return. Those layouts witness
the contract's consistency. They make no claim about the layout inside
the linked crypto library. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubInvalid`.

The [RV64 signature verdict](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubVerifySingle.lean)
starts with the two parsed objects. The linked caller passes the same
signature pointer for both normalization arguments. It ignores the
changed-S status, reloads the context and passes the normalized pair,
the original 32 digest bytes and the parsed key to verification. The
contract relates the return code to those three objects. It allows
arbitrary volatile registers and writes in the private scratch region.
The normalization call may also write the signature object.

Faithful representations force the service witnesses to describe the
original point and scalars. Every admitted sequence through the five
calls ends in the checked SLTU, guard and return to the checker at +342.
The x10 value matches the independent input check, including a concrete
one for `signedVerified`. This return precedes the interpreter's stack
update and the public VerifyScript return.

The [RV64 two-scalar parser](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubPairSingle.lean)
continues the missing-output SINGLE path with the original key and
the shortened signature. For a successful SEC1 parse and two in-range
32-byte integers with nonzero heads, the checked instructions read the
six header bytes and select two 32-byte copies. Each call reaches the
resolved memcpy stub with its own return link and disjoint, accessible
ranges. The copies fill the temporary array below the guard in order.

The compact initializer and the populated call share one representation
contract. Each of the three parser requests admits a response. For every
admitted sequence, the reached DER return restores the saved frame and
leaves one in x10 at CPubKey::Verify +140. The verifier can read back
the original key object and both represented scalars. `signedPair`
witnesses this path for the third input of the signed SINGLE example.
Normalization, ECDSA verification and the public return follow this test.

The [RV64 public parser-failure return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubWitness.lean)
starts from the same selected transaction and two pushes. A matching
key with recognized shape reaches the legacy hash return when the
SINGLE index has no matching output. After either a failed SEC1 parse
or an empty signature body, the checker releases the signature copy
with its original allocation size. Its result survives that call.

The helper stores a false byte and returns one to EvalScript. The
interpreter releases both operands, publishes one empty item and
finishes normally. VerifyScript tests the empty item, releases the
array and returns zero with error two. The early bad-shape proof
and this path use the same interpreter proof after the decision byte.
`RejectsSingle.witness` exhibits the public return after instantiating
the parser calls. The theorem covers clear flags and a selected
input in a block within the weight limit.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubWitness`.

The [RV64 verifier rejection](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubReject.lean)
starts at the same post-hash checker state. A failed SEC1 result returns
zero directly. A successful parse followed by a signature containing
only the method byte calls the lax DER parser with a zero length. The
prologue stores eight zero doublewords, loads the relocated context and
calls the compact parser with the whole 64-byte input. Its caller tests
the length after that return and reads no signature byte on this branch.

Each parser contract permits arbitrary volatile registers and bounded
scratch. It specifies the input bytes, output object, integer result,
link, nonvolatile registers and memory left unchanged. The caller proves
the pinned entry, execution permissions, context, stack, buffer ranges
and restoration on every admitted reply. `RejectsParse.witness` instantiates
those replies and reaches checker offset 342 with zero in a0.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReject`.

The [RV64 public key verifier entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubEnter.lean)
saves the caller in a 192-byte frame and reads the leading byte
from the local key. Its three comparisons choose length 33 for
tags 2 and 3, and 65 for tags 4, 6 and 7. The linked context loads
then give the same static object used by the checker. At the SEC1
call the key pointer still selects the second push, the destination
is the local 64-byte object, and the saved return address is +124.
This claim stops at parser entry.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPubEnter`.

At the [RV64 checker continuation](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubDispatch.lean)
the instruction sequence at +316 reads the object and vtable slot
at offset 48. The installed method matches the comparison, so the
direct call enters CPubKey::Verify with the local key, digest and
shortened signature. Reading the three arguments there gives the same
test as reading the checker registers before dispatch. The saved link
is +342.

The [loaded image](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPubImage.lean)
includes both client functions, all four secp256k1 service entries
and the 208-byte static context after relocation. The pointer chain
and permissions are checked separately from the service contracts.
The mapping alone establishes no result of a crypto routine.

The [RV64 version write](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterReach.lean)
starts with a matching two-push P2PKH input, a supported key shape
and clear flags. For any mode outside missing-output SINGLE, the
selected SignatureHash call takes the branch at +166, clears the
receiver and calls the linked SHA-256 constructor. It resumes at +228
and copies four bytes from the transaction at offset 48. The word
load sign-extends the version. The store preserves its low 32 bits.

The [write request](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterRequest.lean)
checks the entry, link, receiver, stack, permissions and input slice.
The service computes the new SHA-256 state from the measured input.
It can change volatile registers and private scratch below the caller.
Every reply reaches +254 with the version in the receiver, both mode
words, the input stride inverse and the saved checker state. The
[witness](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterWitness.lean)
exhibits one such reply. The [two examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterExamples.lean)
have opposite independent tests and the same four bytes. This proof
stops before the input count and does not compute a binary verdict.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterExamples`.

The [RV64 missing-output return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLegacyReached.lean)
uses the selected checker state all the way through SignatureHash.
The branch at +1278 reads the checked relocation for uint256::ONE.
The linked memcpy stub reaches a service that accepts this request
only at its own return link, with the stack-relative destination,
the pinned source pointer and a count of 32. The service copies a
snapshot. Its permission and separation checks justify every byte.

The shared epilogue compares the guard, restores the saved registers
and returns to the checker at +316. The private frame and result
buffer are separate. The local signature header between them survives,
as do both key copies, the script and the interpreter stack. Reading
the returned digest and local operands gives the clear-flags Script
verdict for the selected input with a matching commitment and a
recognized key shape. The [0x83 example](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLegacyExample.lean)
returns the constant, retains an empty signature and gives a false
local test. This establishes the expected test immediately before
the checker dispatches to signature verification.

The [RV64 input count](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterCountSite.lean)
uses the mask and stride inverse retained at +254. ANYONECANPAY
passes one. The other path reloads both input vector pointers,
divides their difference by 104 and saves the full count. The
selected input and weight bound give a count from 1 through 32768.

The [linked count writer](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterCompactRun.lean)
executes the helper itself for counts below 2^32. It writes a
single byte through 252. For larger counts it submits FD and two
bytes or FE and four bytes. Each call measures its own input before
the service updates the receiver. Every admitted scratch choice
leaves the link, guard and callee saves available for the epilogue.
The [boundary checks](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterCountExamples.lean)
read the stores for 252, 253, 32768, 65535 and 65536. Output script
lengths use the same helper 48 bytes deeper on the stack. The proof
protects all 48 bytes across each reply. The deeper slots also give
the expected bytes for zero and a one MiB script.

The two paths [rejoin at +274](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterCountReady.lean).
The effective length occupies the same stack slot on both paths.
The SHA state represents the version and the CompactSize count from
the independent signing preimage. Each SIGHASH_ALL example has
`01 00 00 00 03` in the pending buffer. The first input record is
the next write. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountExamples`.

The [RV64 effective position](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeCursor.lean)
starts at zero. ANYONECANPAY loads the original selected offset
from the stack. Otherwise the running offset supplies the input.
[Both measured calls](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModePoint.lean)
use that same row. For every regular method and every admitted SHA
reply the [first outpoint](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeReach.lean)
extends the independent count prefix by 36 bytes. Method 0x81 on
the 520-byte fixture reaches +358 with 41 bytes in the receiver and
208 in the saved offset. The full vector reaches +588. These claims
end before the corresponding script writes.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeExample`.

The [RV64 selected record](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeChosen.lean)
carries its original position through both GetOp passes and the
script count and payload. The [sequence](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeReturn.lean)
uses the saved original offset. The comparison uses the effective count.
Every [regular ANYONECANPAY path](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeIsolated.lean)
then exits at +690 without a second record read. Method 0x81 on input two
has the first 71 bytes of the signing message at this point. The output
count has yet to be written.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeIsolatedExample`.

The [RV64 sequence test](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeSkip.lean)
sends nonselected NONE and SINGLE inputs to the checked zero store.
Other nonselected rows retain their original sequences. The
[effective vector](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeInputs.lean)
reaches +690 for every permitted SHA response, with the selected
script and its original sequence emitted once. A
[concrete execution](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeInputsWitness.lean)
recovers the exact measured prefix for each regular method.
The SIGHASH_NONE example has 153 bytes at this point, before the
output count and the final two words.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeInputsExamples`.

On SIGHASH_ALL, the [RV64 input loop](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterInputCursor.lean)
keeps the selected index separate from the current position and
its 104-byte stride. The [two outpoint writes](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterPointPath.lean)
consume the transaction ID in place and then the output number from
a stack copy. Each return must preserve the saved cursors, pointers
and original caller. The resulting receiver matches the signing
preimage through that output number for any active row.

[Both ordinary spends](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterPointExamples.lean)
reach the script test at +588 with input zero active and input two
selected. The receiver holds 41 bytes of their common preimage. The
two verdicts here come from the independent checker operands.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPointExamples`.

The [RV64 nonselected branch](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterSkipPath.lean)
clears a temporary script, passes zero to WriteCompactSize and
reloads the zero length before bypassing the payload. The
[sequence write](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterSequencePath.lean)
reads the original sequence at offset 72 of that same input.
Returning from SHA advances both the row number and byte offset.
An [interval](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterRows.lean)
can be empty and can occur before or after the selected row.

The [selected script test](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterSelectedPath.lean)
follows the version, input count, 41 bytes for every earlier input
and 36 bytes for the selected outpoint. Both examples have index two,
offset 208 and a 123-byte prefix. The check stops before reading
the selected script. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSelectedExamples`.

The [two RV64 signing scans](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterScriptPass.lean)
call the linked GetScriptOp on each remaining suffix and once at
the end. A separator byte inside the commitment belongs to its
push. The first scan subtracts zero separators from the processed
length. After the CompactSize write the second scan supplies the
end pointer for the [measured SHA payload](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterScriptPayload.lean).
The four-byte result of a matching signature deletion and the
usual 25-byte script both follow this path.

The [input loop](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterInputsReach.lean)
writes the selected sequence and every later unselected record.
At +690 the saved row number equals the input count and the receiver
contains the entire modified input prefix. Both ordinary examples
have three inputs and 153 bytes in the stream. The decision here
still describes the checker operands. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputsExamples`.

The [RV64 output selector](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeOutputCount.lean)
reads the same saved method. NONE submits zero and returns directly
to +710. In-range SINGLE submits the original input index plus one.
The remaining methods measure the original output array. Both latter
paths return to +1126 before testing the count. The
[first position](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeOutputPosition.lean)
is either the row test or the lock time. The
[two examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeOutputExamples.lean)
cover both links with the exact preimage prefix through the count.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputExamples`.

The [RV64 output count](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterOutputCount.lean)
comes from the transaction's two output pointers. After shifting
their distance by three, MULW recovers the number of 40-byte
records. The weight bound puts this count below the sign bit.
The [count return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterOutputWitness.lean)
at +1126 preserves the transaction and carries the original count
in x18 and the complete prefix in the SHA receiver. Both examples
have written 154 of 172 bytes here. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputExamples`.

The [RV64 output loop](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterOutputRows.lean)
starts at +1126. It skips an empty vector and advances both the
index and the 40-byte offset before each call. The [linked writer](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterOutputThrough.lean)
copies the amount into its own frame, reads the script length
from the original record and calls the nested CompactSize writer.
It reloads the length and submits the stored payload only for a
nonempty script. Both paths compare the guard and restore the
cursors before returning to +1168.

The [RV64 output loop](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeOutputRows.lean)
writes each original row for ALL and exits after the count for NONE.
In-range SINGLE constructs [blank rows](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeBlankStep.lean)
before the selected position. Each blank contributes eight all-ones
bytes and a zero length. The two inline tag reads both observe zero.
The selected row uses the original amount and script. At +710 every
admitted SHA response sequence has produced the independent signing
prefix through the last effective output. A [witness](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeOutputsWitness.lean)
also supplies a response path and the measured count. This includes
ANYONECANPAY and ends before the lock-time and method writes.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsExamples`.

At [the lock-time load](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterOutputsWitness.lean)
the receiver contains all but the last eight signing bytes. The
two examples both reach +710 after 164 bytes. This claim stops
before the lock time, method and final hash calls. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputsExamples`.

The [regular RV64 trailer](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeTrailerFields.lean)
reads the transaction lock time and saved unmasked method. Through
+726 and +740 the final two writer calls append four bytes each.
For every admitted reply sequence the [receiver](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeMessageWitness.lean)
holds the entire independent message at digest setup. Finishing the
state and hashing its digest gives the legacy digest. This last
identity is mathematical. The claim ends before the linked digest calls.
The three weighted examples use 0x81, NONE and in-range SINGLE.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeMessageExamples`.

The [last two writes](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterTrailerFields.lean)
take lock time from the transaction and method one from the saved
argument. Each passes a four-byte copy to the same receiver. At
[the digest setup](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterMessageWitness.lean)
at +740, its count and buffered state represent the complete
method-one preimage. Finishing that state and hashing the result
determines the independent digest. Both examples supply the same
172 bytes here. This claim precedes the linked Finalize and Reset
calls. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterMessageExamples`.

The [regular RV64 digest path](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeDouble.lean)
uses the saved result pointer and measured receiver for each signing
mode outside missing-output SINGLE. The same guarded fill, two
Finalize responses, checked reset and intervening write reach the
checker at +316. [The returned pointer](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeHashExamples.lean)
supplies all 32 bytes for 0x81, NONE and in-range SINGLE. This claim
depends on the existing fill and SHA contracts. It ends before the
checker consumes the digest.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashExamples`.

At +740 [the RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterDigestClear.lean)
loads the saved result pointer and calls the resolved memset stub.
The existing fill service clears 32 bytes there. Each
[Finalize call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterFinalRequest.lean)
uses the linked symbol, a measured receiver and a disjoint output.
The crypto contract computes from the receiver's actual chaining
words, pending bytes and count. It permits arbitrary scratch below
the signing frame and changes to volatile registers.

Between the two calls [Reset](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterReset.lean)
executes the linked guard, eight initialization stores, count store
and return. [Write](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterRehash.lean)
takes the first 32-byte digest from the result area. The final
store replaces those bytes with their hash. All permitted replies
lead through the checked epilogue to +316 in the checker, with the
result pointer in x10 and the original caller restored. This
return covers the private stack below the checker and its result.
The earlier constant SINGLE path retains its tighter frame.

[Both ordinary examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterHashExamples.lean)
read the same 32 bytes at x10. The SHA Write and Finalize bodies
remain explicit crypto services. This return precedes ECDSA
verification. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterHashExamples`.

The [RV64 checker](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterResumed.lean)
reads the key, shortened signature and digest from the returned
memory. The proof isolates the result update to reuse the existing
caller lemmas. A separate frame proof transfers those reads back
to the actual state, which can also contain private stack writes.

For a weighted two-push spend with a matching key hash and
a successfully parsed key of a recognized shape, the
[regular digest](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxRegular.lean)
and [missing-output SINGLE](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxSingle.lean)
paths both reach the lax verifier under the existing object
representation and service contracts. Each uses the actual last
signature byte and an accepted lax layout of the remaining bytes.
Every admitted reply leads to the clear-flags Script verdict.
The [return witnesses](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxPublic.lean)
retain the same checker, supplied digest and cleanup through the
ABI return at 0x6200 with the Boolean in x10 and status zero or two.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSingle`.

The [RV64 lax parser](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxStage.lean)
discards leading zeros and checks both significant widths before
placing the two integers in the compact record. An absent second
payload skips the copy. Excessive width or a failed compact parse
routes through the reset that maps overflow to the zero pair.
The [verifier](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxVerified.lean)
uses that reached record, the parsed key and the original digest.
Under the existing representation and service contracts, every
admitted response agrees with the independent test. A witness
includes both measured transfers or their checked bypasses. This
claim ends at the checker after the verifier returns.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerified`.

A [failed key or signature parse](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxRefusal.lean)
forces the independent clear-flags result to false for the selected
two-push input with a matching key hash and a recognized key shape.
The nonempty signature push supplies the actual method byte. Both
the regular digest and the missing-output SINGLE path have
[witnesses](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxRejected.lean)
through the public RV64 return at 0x6200 with restored ABI registers,
zero and status two. These paths retain the weight and transaction
selection premises and require no scalar verification result.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxRejected`.

The [RV64 lax reader](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxLayout.lean)
checks the SEQUENCE header, both INTEGER tags and their extended
lengths on the original shortened signature. Each loop skips only
leading zeros and accumulates up to three significant length bytes.
For a [malformed signature](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLaxMalformed.lean)
the parser and public-key verifier return zero after a successful key
parse. A failed key takes the earlier rejection. The same verifier
entry admits a response at each service. A valid field layout reaches
the first scalar scan at +294. Scalar overflow and the final Script
verdict are separate obligations.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMalformed`.

The [regular RV64 verifier](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictRegular.lean)
accepts a matching parsed key and the measured fields of a strict
DER signature. The selected input belongs to a weight-bounded block
and the supplied coins are in input order. Under the existing faithful
representation and service contracts, every permitted run returns the
independent clear-flags result. The [same path](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictRegularReturn.lean)
witnesses the measured digest, original CHECKSIG caller and public
return at 0x6200. The examples include both method-one verdicts and
the zero-scalar rejection under ANYONECANPAY with present SINGLE.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictRegularExamples`.

[The public theorem](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterPublicAll.lean)
keeps the original call, the two measured hash requests and the
verifier replies together. It applies with flags clear, an ordered
coin list, a selected input in a weight-bounded transaction, two
unlocking pushes, a matching recognized key that parses, method
one, and two 32-byte signature fields below the group order with
nonzero leading bytes. It uses the existing faithful encoding of
the opaque key and signature objects and the measured crypto
services. The verifier result follows from its actual operands.

[The signed and changed signatures](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterPublicExamples.lean)
return to 0x6200 with the caller restored. The signed input returns
one in x10 and status zero. The changed signature still parses and
returns zero in x10 and status two. Replay both with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicExamples`.

For every regular mode the [copied operands](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeResumed.lean)
survive with the measured digest in the original checker. With a key
of the recognized shape, either a failed key parse or an empty DER
body gives the independent false result. The [reached public caller](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterModeRejection.lean)
restores its registers and returns zero with status two. Method-only
NONE and in-range SINGLE reach this result through their distinct
signing messages. Both use the previous parser and SHA contracts.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRejectExamples`.

After the ordinary signing return, [the RV64 checker](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWriterRejectAll.lean)
can reject before verification. A matching key of recognized shape
may fail SEC1 parsing. If the key parses but the signature contained
only the method byte, the DER initializer returns with an empty body.
The same caller proof follows both failures through the release of
the copied signature, the interpreter and the public return.

[The two spends](../../BtcLean/Impl/ISA/Spend/LegacyHashAllRejected.lean)
separate these cases. Each uses method one. One has the generator
key. The other has a parseable signature encoding two ones. Both
return zero with status two and the original saved registers.
Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRejectExamples`.

[The RV64 short-form parser](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashShortPairTrace.lean)
checks both length bytes and walks the original leading zeros.
Each significant field occupies one to 32 bytes. The proof follows
the linked memcpy stub to 0x5700 and uses the existing snapshot
operation `move` on each measured request. The general copy contract
[checks the spans, alignment and return link](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashShortCopy.lean)
and agrees with every answer of the narrower `respond` table.
That table alone does not supply all variable-length copies.

[Both public results](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashShortStrict.lean)
follow for a strict signature that parses and a matching parsed
key under the same clear flags, block, input, coin, unlocking
push and crypto assumptions. They cover method one and SINGLE
without the corresponding output. The original two integers
determine the compact object and the verification equation.
The witnesses restore the caller at 0x6200 and read x10 and the
status word at 0x4000. With flags clear a sign-padded high-S partner
passes and the two single-byte ones fail after parsing. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashShortExamples`.

[The strict RV64 paths](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictEncoded.lean)
require a matching parsed key and strict DER. They cover method
one and missing-output SINGLE with clear flags under the same block,
coin, unlocking and service assumptions. Scalar values can be zero,
at least the group order or longer than 32 significant bytes.

[Both measured scans](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictStaged.lean)
reach the snapshot copy service with count zero when a field contains
only its required zero. A wide field skips its copy. A wide first
field also sets a marker that survives the second scan. Either
width failure enters the clearing code directly. Two fitting fields
first reach the normal compact call. Its zero response also selects
the [eight clearing stores](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictLinks.lean).
The cleared pair uses a separate return link. Both routes preserve
the original key and digest. A successful DER return still allows
ECDSA to reject the retained values.

[The four rejection examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStrictExamples.lean)
return zero in x10 and two in the status slot. They use one
faithful representation and the same 172-byte signing message.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictExamples`.

The [RV64 hash decision](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLegacyChoice.lean)
starts at the selected checker call. The input vector has a 104-byte
stride and the output vector has a 40-byte stride. The proof recovers
both lengths from the actual endpoints, the signed shifts and the two
linked inverse words. The input bound follows from the selected input.
The mode uses the low five bits for the SINGLE test. The frame preserves
the original unsigned byte, including ANYONECANPAY.

An absent SINGLE output selects the copy at +1278. A present output and
all other base modes select the hash writer at +166. The guard, original
result pointer and every saved register are in their checked slots at
either destination. The caller data and script lie outside the callee
frame.

The [RV64 selected call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashSelectedReach.lean) uses
the same transaction as the x86-64 checker. A caller supplies the
checker fields and the bounded transaction image. The loader installs
the executable bytes and the scripts, and its zero-filled instance
still gives the earlier fixtures. The checked instructions and runtime
calls preserve the supplied fields. The transaction region is readable
and outside the writable heap. The callee receives the selected index,
the spent amount by address, base version, a null cache, the locking
script and the original unsigned mode byte.

At that point the signature buffer holds the shortened signature,
including the empty case. Reading back the transaction and operands
gives the expected legacy digest and signature test. The latter equals
the clear-flags Script verdict for a matching commitment and a supported
key shape. The [one-byte and 520-byte examples](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashSelectedExample.lean)
exercise input two with a missing output and with an ordinary mode.
The checked execution stops at the call. The callee and the eventual
VerifyScript return remain open.

At the [RV64 signature hash call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCheckerHashReach.lean)
the original signature has been copied in full, either by the
single-byte instruction path or by the resolved memmove. The checker
reads the final byte, shortens the logical end by one and retains the
complete capacity. Even a one-byte input has a readable mode and an
empty payload. The call sets the actual return link and passes the
script, mode and base version in registers. The transaction pointer,
index and cache are reads from the same checker. HashArgs.selected
identifies the values under the caller layout hypothesis. This step
ends at the callee entry, before digest computation.

The [RV64 signature allocation](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCheckerReach.lean)
starts with the two original nonempty pushes and a matching HASH160.
The checked method loads the second vector and calls the linked
memcpy stub with 33 or 65 bytes. The proof establishes accessible,
disjoint source and destination ranges. The scoped response copies
the full snapshot into the local array and preserves every other
byte. The checker reads the local tag again, then subtracts the
signature vector pointers. Operator new receives that exact size,
including the trailing hash mode. The allocator can reuse the
builder's region after cleanup. Every live object ends before that
region. The claim ends at the reload of the original signature.
The signature copy, digest and verification result remain open.

For a [matching malformed key on RV64](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBadShape.lean),
the public verifier reads the empty top item, writes error two and
skips both the empty saved copy and the null payload. Its only
remaining delete is the 96-byte header array. The guard check and
return restore the caller with zero in a0. The theorem uses two
nonempty unlocking pushes, an exact 20-byte commitment and clear
flags. It does not cover a well-shaped key that fails point parsing.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBadShape`.

For a [malformed matching key on RV64](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashFalseEval.lean),
CHECKSIG consumes the signature and key and writes one empty item.
The constructor skips both allocation and copying. The depth check
sees one item, the reader is released and EvalScript returns one to
VerifyScript at +328 with zero in the error word. The final verdict
still depends on the caller testing the top element.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseEval`.

The [RV64 CHECKSIG operands](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashFalseSelected.lean)
are released in order, first the public key and then the signature.
The calls pass their original pointers and exact allocation lengths.
The two updates leave an empty four-slot stack. EvalScript reads
its local result byte and, for the malformed matching key, selects
the linked false vector at +7474. Filling the slot is still ahead.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseSelected`.

The [RV64 EvalChecksig return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashFalseResult.lean)
separates the status in a0 from the signature decision at offset 202
in the caller's frame. With NULLFAIL clear a malformed matching key
leaves a zero byte and returns one. Both script lengths fit inline.
The guard check and the 13 saved words restore the caller at +7352,
with the original inputs, cursor and opcode available. The stack
update and the final VerifyScript return are separate obligations.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseResult`.

The [RV64 public key test](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBadKey.lean)
loads both vector pointers and the first data byte at the linked checker.
The compressed, uncompressed and hybrid tag comparisons agree with
`Spend.keySize` for every leading byte. If the tag is unsupported or
the length differs, the method checks its guard and returns zero to
EvalChecksig at +530. A correct size reaches the key copy at +146.
Neither branch assumes the signature verdict. Publishing the result
and returning from VerifyScript are separate obligations.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBadKey`.

[The RV64 encoding decision](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Outcome.lean)
continues from EvalChecksig +484 for all consensus flags.
[Encoding failure](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Rejected.lean)
returns through the caller's saved, even link in x1 with zero in
x10 and SIG_DER in the error field. This path skips the public
key checks and leaves the signature result byte untouched.

[Encoding success](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Accepted.lean)
leaves the actual flags in x9. Both policy tests in the public
key encoder are clear. Its checked return leads to the indirect
call through the linked checker object. The original vectors,
base version and script code reach CheckECDSASignature. This
theorem ends at that method's entry on success and assumes the
two live items and saved caller state at +484. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Outcome`.

The [RV64 transaction checker entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCheckerEntry.lean)
binds the two encoding loads and both real RETs before the checked
indirect call. With flags clear, these two encoding routines return
one. The loaded checker and its first virtual slot select
`CheckECDSASignature` at the pinned address, with the original vectors
and independently derived script code. The method's signature decision
and transaction binding remain open. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry`.

[EvalChecksig's signature encoding call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Called.lean)
starts at +484 with two owned entries, base version and the
consensus word in x9. [The fixture](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Image.lean)
loads the pinned helper immediately before CheckPubKeyEncoding
and supplies executable permissions for both encoder entry points.

[CheckSignatureEncoding](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Answer.lean)
accepts vectors up to 520 bytes as inputs. It skips the strict call
when DERSIG is clear or the vector is empty. Otherwise the two
header words supply the exact pointer range to the nested call.
Both returns restore the registers and follow the saved link.
[The checked call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Called.lean)
sets that link to EvalChecksig +494.
Success preserves the prior status. Failure returns zero and
writes SIG_DER (23) at 0x4000. The two live stack entries and
the script code survive both outcomes.

The two-entry call uses nonempty data from the interpreter stack.
The empty case belongs to the encoder theorem. Neither theorem
assumes the ECDSA result or establishes the path from VerifyScript
to +484 with nonzero flags. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Called`.

The [RV64 encoding site](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashEncodingSite.lean)
retains both input vectors and the independent script in the caller.
Only a signature push larger than 28 bytes reaches the resolved free
stub. The scoped release responds at 0x5600 for the allocated buffer
and the return link at +604. It preserves modeled client memory.
The fixture loads the checker address point at 0x4800 and binds its
two method slots to the ELF relative relocations. No transaction data
or signature result is inferred from these addresses. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingSite`.

The [RV64 deletion return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDeleteReturned.lean)
checks the branch after the final opcode read, the last zero-length
move on a match, the inline assignment, guard and return. `reachDeleted`
preserves the original 25-byte script or assigns four bytes to the same
object. The count in `a0` equals the number of matching pushes and the
caller resumes at +396 with both outputs tied to the independent model.
The signature decision remains open. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReturned`.

The [RV64 deletion scan](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDeleteScanReach.lean)
checks every comparison, call to the linked null-output reader and
retained range. `reachDeleteScan` reaches the branch at +536 with the
independent `findAndDelete` result in the temporary script. The count
is one precisely when the full signature equals the hash. No start
inside the hash is considered. Publication to the caller and the
signature verdict remain open. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteScanReach`.

The [RV64 deletion insertion](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDeleteTestReach.lean)
proves the temporary result receives exactly the next retained range.
`DeleteLoop.append` covers both the first empty range and later ranges
of up to 25 bytes. The linked code moves an empty suffix, updates the
length and uses the same `ForwardCopy.run` rule as the signature builder.
`reachDeleteTest` takes the concrete first iteration to +198. The
comparison and signature verdict remain open. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTestReach`.

The [RV64 deletion entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDeleteReach.lean)
passes the two real scripts to `FindAndDelete`. The checked prologue
loads the actual count from the second object, subtracts the bias only
for the allocated case, initializes the iterator to the first byte of
the locking script and clears the temporary object. `reachDeleteLoop`
stops at +114 before the first comparison. The comparisons, the deletion
result and the signature verdict remain open. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReach`.

The [RV64 builder return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPushReach.lean)
starts with the same two pushes and matching key. `reachSignaturePush`
proves the builder returns to the helper at +388 with exactly
`Script.pushEncoding` of the signature, including the hash type. Up to
27 bytes the push stays inline. For 28 to 520 bytes the copied header
and payload occupy the fresh buffer with its measured capacity. Both
paths preserve the locking script and both unlocking vectors. The caller
still has to run `FindAndDelete` and verify the signature. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach`.

The [RV64 growth return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashGrowthReach.lean)
covers 28 to 520 signature bytes. The builder computes the capacity
from the encoded push size and calls `change_capacity`. Its linked stubs
reach the allocator and `memcpy` contracts. The original push history
places every retained byte below the fresh allocation. The routine
copies one to three header bytes, stores the pointer, capacity and
biased size, checks the guard and returns to the builder at +490.
The payload and signature check still follow this return. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthReach`.

The [RV64 inline return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashInlineReach.lean)
covers every matching key and signature length from 1 to 27, including
an object filled exactly to its 28-byte limit. The helper resumes at
+388 after a zero-byte suffix move, count update, finite byte loop and
guard check. The returned object holds `Script.pushEncoding` of the
original signature. It retains both input vectors and the original
locking script. Checking the signature and returning a verdict still
remain open. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReach`.

The [RV64 storage decision](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCapacityReach.lean)
uses the length of the whole signature push. With a one-byte header,
27 bytes fill the inline object and 28 already require growth. The
shared size lemmas bound every larger request from 43 to 784 bytes
and prove freshness when the live bytes lie below the reserved area.
This step ends before allocation or payload writes. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCapacityReach`.

The [complete RV64 header](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashHeaderReach.lean)
contains exactly `Spend.signatureHeader` in the inline object at offset
88 of the signature helper. A direct push needs no further change.
Lengths 76 through 255 make a second insertion, leaving two bytes.
Longer elements shift the empty suffix by two, then write the low and
high length bytes in order. All paths preserve the original inputs
and reach the payload code at +82 or +288. The payload itself and the
builder return remain open. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderReach`.

The [RV64 insertion return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashMarkerReach.lean)
resumes at the observed builder link with a one-byte script. Its byte
equals the first byte of `Script.pushEncoding` on the original signature.
The caller still owns both input vectors, the complete locking program
and its saved frame. At count zero the checked stub reads the linked
memmove slot and the same copy service preserves the entire memory.
The insertion itself stores the new size, writes one byte, checks its
guard and retires the compressed return. The proof also covers adding a
second byte to a one-byte vector. The remaining header and payload
writes still need to be connected. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashMarkerReach`.

The [RV64 signature marker](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashInsertReach.lean)
comes from the actual vector bounds, including the hash-type byte.
The three lengths select the byte at builder stack offsets 27, 28 or 30
and the matching continuation at +82, +250 or +380. The first byte
passed to the linked insertion at `0x3b96ac` equals the head of
`Script.pushEncoding` even when the original unlocking push used a
longer form. All writes so far lie in the builder frame. The adjacent
locking script and the input vectors survive. The check stops at the
insertion entry. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertReach`.

The [RV64 signature builder](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBuilderReach.lean)
receives the original signature vector and an empty 32-byte `CScript`
at `0x3d2604` with link `EvalChecksig+388`. The adjacent object contains
the complete 25-byte locking script. `ForwardCopy.run` checks the loop
by induction. `rv_copy_step` decodes the linked blocks and checks the
read, write, cursor advances, branch and unchanged registers. Every
other read retains its original value across the copy. The caller
retains both input vectors and all saved registers. The builder and
`FindAndDelete` still need their own return proofs. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBuilderReach`.

The [RV64 locking arguments](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBound.lean)
reach the helper from the second call to `EvalScript`. The reader,
stack growth, four hash responses, selection and deletion preserve
s5 and the four argument slots. `AtSigCall.bind` fixes the script
range at `[0x10000, 0x10019)`, the flags and version at zero, the
execution record at verifier SP + 344 and the checker pointer at
`0x4800`. `existsBoundSigCall` supplies a run for every matching
input. The pointer still needs a checker object and a transaction.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBound`.

The [RV64 strict encoding helper](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Result.lean)
returns the independent BIP66 bit. A readable, nonwrapping vector
shorter than 2³¹ bytes must lie outside the 32-byte frame. The
[entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Entry.lean)
rejects lengths outside 9 through 73 before loading signature
data. The remaining blocks check the outer tag and length, the two
INTEGER lengths, signs and padding. Every load has a proved bound.

Both outcomes use the same [guard and return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBip66Return.lean).
Only the guard and link spill slots change. For nonempty inputs
the bit equals `Der.isStrict` on the body for every method byte.
This helper alone makes no claim about the caller's flags or
the outcome of signature verification. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Result`.

The [RV64 signature call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashSignature.lean)
reaches `EvalChecksig` at `0x648b40` with link `EvalScript+7352`.
The reached registers and memory contain the ten arguments. Memory
also holds both original vectors, the initialized output byte and
the pinned helper bytes.
The script end and error pointer are concrete. The script start,
flags, execution data and checker come from the four observed frame
words. The version is the reached s5. Binding those words to the
verifier entry and the checker to the selected transaction remains open.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashSignature`.

The [RV64 matching path](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCheckSig.lean)
checks the call into the separate popstack helper and its nonnull
branch. The helper restores its frame and tail-calls sized delete
with the actual capacity. The stack limit check uses the live
multiplier. The final reader call consumes byte 24 and the loaded
jump table selects `EvalScript+2240`, with the two original items
and four charged opcodes. No signature check has run at this point.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig`.

The [RV64 verifier return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashReject.lean)
proves rejection when the selected key misses its commitment. The verifier
releases the signature and key, skips the null Boolean, frees the array,
checks its guard and returns false with EQUALVERIFY error 11. This path
never invokes a signature checker. It allows every admitted comparison
result and uses the sequence pool for allocation and release.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashReject`.

The [RV64 mismatch return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashFailureEval.lean)
resumes at the checked error block, reloads the empty alternate stack and
stores error 11. A sized delete releases the twenty-byte reader buffer.
The epilogue verifies the canary, restores the registers and returns zero
to `VerifyScript+328` with the status intact.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureEval`.

The [RV64 return frames](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDecisionFrame.lean)
start at the locking call with return offset 328 in `VerifyScript`.
The hash scratch region, current stack and heap are disjoint from both
save areas. The checked token reads, comparison and Boolean publication
preserve both frames and the two guard reads on either branch.
The [selector proof](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCallerEntry.lean)
starts with the zero P2SH selector saved at offset eight before the
locking call. The two interpreter frames, the stack header and the
error word leave that selector intact for the public success path.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame`.

The [RV64 branch proof](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBooleanDecision.lean)
checks the two end-pointer writes and the reload of opcode 136.
The published result selects the linked popstack call on equality or the
error path at `EvalScript+15818` on a mismatch. The stack and frame still
need to be discharged on each path.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanDecision`.

The [RV64 short copy](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashBooleanFilled.lean)
follows the static vector selected by the actual comparison. The false path
performs no payload access. The true path loads one byte from `0x13000`
and writes it into the returned buffer. Both paths arrive at `EvalScript+6408`
with the inverse loaded during the operand count still in `s4`.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFilled`.

The [RV64 Boolean preparation](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPrepareBoolean.lean)
selects the initialized vector using the checked equality bit.
The new `rv_stores` tactic follows successive decoded writes while
checking address alignment and mapping preservation. The false object
is empty. The true path requests one byte at `EvalScript+6354` and
reuses the address of the digest after its checked release.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPrepareBoolean`.

The [RV64 operand releases](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashAfterOperands.lean)
follow both sized deletes with the compared pointers and their exact
capacities. Each call returns at its linked address. Core reloads the
shorter stack after the first release. After the second, the original
signature and key occupy two slots and `s0` still holds the comparison.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterOperands`.

The [RV64 comparison](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCompared.lean)
reaches the resolved library with two readable, separate 20-byte ranges.
The [RV64 contract](../../BtcLean/Impl/ISA/RV64/Memcmp.lean) preserves
memory and saved registers and returns a sign-extended C int. Its sign
comes from the actual ranges. All permitted replies lead to the same
bit in `s0` at `EvalScript+6194`. Both operands are still on the stack.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared`.

The [RV64 equality entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashEqualEntry.lean)
uses the current reader vector and stack after the fourth insertion.
The next byte comes from the original locking script at offset 23.
After the checked reader return, the linked dispatch table selects
`EvalScript+1994`. This reaches the handler before either item is popped.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualEntry`.

The [RV64 commitment push](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashPushCommitment.lean)
uses the fourth slot without replacing the array. The linked depth
check reaches EvalScript +508. The two operands occupy separate
allocations and the reader keeps a separate copy. The comparison
itself follows this point. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashPushCommitment`.

The [RV64 commitment read](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashReadCommitment.lean)
uses the reader references and empty vector established before
HASH160. The pointer and biased length come from the original
prevector. GetScriptOp returns to EvalScript +400 with the exact
twenty bytes in the reader vector and the cursor at byte 23.
The bytes can differ from the digest on the stack. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashReadCommitment`.

The [RV64 commitment allocator](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashSpare.lean)
tracks the next unused slot through duplication, hashing and both
releases. At the next opcode the private index is three. Reading
twenty bytes can reuse the freed reader slot without advancing the
index. The fourth payload fits in the existing array. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashSpare`.

The [RV64 depth check](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCommitment.lean)
reads the linked multiplier for 24-byte vectors. It counts three items
on the main stack and none on the alternate stack. All four hash
responses preserve the cursor and the charge, so the reader resumes
at the direct push with all 23 pending bytes unchanged. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCommitment`.

The [RV64 stack after OP_HASH160](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashStacked.lean)
holds the original signature and key, followed by the new digest.
Two checked stores advance the payload and stack ends. The linked
delete receives the local allocation and its twenty-byte capacity.
The caller returns to the stack-depth test at `EvalScript + 460`
with room for the commitment. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashStacked`.

The [RV64 digest copy](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCopied.lean)
uses the same memmove binding as a multi-byte push. The proof recovers
the protected jump slot from the original loader even when the key
has just one byte and the earlier copy bypassed the stub. The checked
call and concrete response place all twenty bytes in the third payload
slot at `EvalScript + 1960`. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCopied`.

The [RV64 digest allocation](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashAllocate.lean)
follows the release of the duplicate. At `EvalScript + 1912`, the
allocator returns the third payload slot for a twenty-byte request.
The earlier growth calls identify the array and the retired pointer.
The proof checks all twenty bytes against the two live items, the
entire array and the separate source vector. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashAllocate`.

After [RV64 Core computes HASH160](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDrop.lean),
the interpreter reads the existing stack header and pops only the
duplicate key. The checked delete call passes the pointer and size
from that third slot. The same pool service returns at
`EvalScript + 1850` with the loop registers and the new stack end.
The digest remains in a separate local vector. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDrop`.

The [RV64 Core HASH160 result](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashReturned.lean)
starts with the two unlocking pushes. Each method receives its
own choice of callee scratch after its arguments are fixed. The
linked RIPEMD-160 constructor sets five words, resets the count
and checks its guard. Write takes the actual SHA-256 temporary.
Finalize uses the returned reference and the saved allocation.
The local vector at `sp + 816` contains exactly `HASH160(key)`
when the interpreter resumes at `EvalScript + 13070`. The three
stack items are still present. Replacing the last item requires
the next interpreter blocks. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashReturned`.

After the [RV64 SHA-256 calls](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashRipemd.lean),
the interpreter reaches the RIPEMD-160 constructor at `0x65f91c`.
The proof checks the header reload, the size branch and both
calls in EvalScript. It models Write and Finalize with the shared
SHA-256 services. Each returns through the incoming link, with
independent arbitrary scratch in `[0x7000, 0x7660)`, poisoned volatile
registers and the specified method result. The contract assumes
the methods return safely within that bound. Their machine bodies
remain outside this proof. All 32 digest bytes, the original stack
items and the guard are available at the next call. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemd`.

The [RV64 SHA-256 constructor return](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashWrite.lean)
checks the guard, the eight low-word stores, the zero input
count and the reloaded link. The caller obtains both key pointers
from the third stack slot. It calls Write at `0x66eb84` with the
copied key and their difference as the length. The proof stops
at the method entry. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite`.

The [RV64 constructor](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashShaPrologue.lean)
uses the stack and destination from the caller. The proof checks the
guard load, the eight initialization stores, the byte count and the
return to the saved link. HASH160 and transaction signing allocate
different receivers and use the same instruction proof.

The [RV64 SHA-256 constructor call](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashShaCall.lean)
clears thirteen words at stack offset 1352 and calls `0x66eb06`
with that address in x10 and a link to `EvalScript + 13000`.
The loaded caller includes both constructors and their Write and
Finalize methods. The guard pointer, copied key, other two items,
zeroed digest and unread suffix survive the stores.
The proof stops at the constructor entry. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashShaCall`.

The [RV64 digest fill](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashSha.lean)
starts with a single byte store. The PLT reads the resolved memset
target from the protected jump slot. The same service that fills
the verifier's 32-byte ranges clears the remaining 19 bytes. After
the return the saved opcode selects `EvalScript + 12938`. The top
slot still holds the copied key, and the SHA-256 setup has yet to
run. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashSha`.

The [RV64 digest allocation](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashDigest.lean)
follows the linked OP_HASH160 code to operator new. The allocation
service returns a free 20-byte slot at `EvalScript + 1714`. The
earlier growth calls identify the live array and key copy. The
new slot overlaps neither, and only the local header changes in
memory before the return. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashDigest`.

The [RV64 OP_HASH160 entry](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashEnter.lean)
uses the word at offset 360 in the loaded dispatch table. It reaches
`EvalScript + 1630` with opcode 169 in both argument registers. The
counter has advanced to two, and the cursor points at the hash push.
The three occupied slots and the remaining script survive the read
and the count store. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashEnter`.

The [RV64 OP_DUP caller](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashCopy.lean)
derives capacity two from the actual unlocking allocation history.
The [pool](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashServices.lean)
then supplies the allocation, movement and release calls. At
`EvalScript + 372` the new array holds three items, the two key
buffers are disjoint, and OP_HASH160 is still unread. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashCopy`.

[The flagged RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifyUnlockFlagSelected.lean)
enters VerifyScript with the complete Core word in x13, the
witness header in x12 and the checker in x14. The checked
[first return](../../BtcLean/Impl/ISA/RV64/VerifyUnlockFlagFirst.lean)
preserves the word in x9 and the witness pointer in x18. The two
cursor values encode only whether the witness is empty. No item
count or witness data are read on this prefix.

Both P2PKH pushes fit the unlocking page. At VerifyScript +224
the main stack holds the original signature and key, and the
checker still supplies the transaction and input index from the
same loaded bytes. The proof stops before the P2SH copy decision.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyUnlockFlagSelected`.

[The next RV64 call](../../BtcLean/Impl/ISA/RV64/VerifyBackupSelected.lean)
takes the P2SH bit from this return. When set, the verifier copies
both items into a reserved array. Each item follows the measured
[single-byte or memmove path](../../BtcLean/Impl/ISA/RV64/VerifyCopySlot.lean).
Both branches reach the locking interpreter after its two fills.

[OP_DUP](../../BtcLean/Impl/ISA/RV64/VerifyBackupHashSelected.lean)
grows the active stack. Its third slot initially holds another copy
of the key. [OP_HASH160](../../BtcLean/Impl/ISA/RV64/VerifyBackupSelectedDigest.lean)
replaces that copy with the digest and preserves the saved stack.
The four [hash method calls](../../BtcLean/Impl/ISA/RV64/VerifyBackupHashThrough.lean)
allow independent scratch space under the existing contracts.
At EvalScript +372 the checker still names the original body and
index. The witness emptiness and flag word agree with that same
input. The 20-byte commitment is the next push. Comparison and
the public verdict lie beyond this theorem.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyBackupSelectedDigest`.

[The next push](../../BtcLean/Impl/ISA/RV64/VerifyBackupCommitment.lean)
uses a separate temporary reader and the fourth slot of the
active vector. [The opcode loop](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashLoopFrame.lean)
keeps the caller's consensus word and protects the optional
backup during the next read and charge. OP_EQUALVERIFY calls
memcmp on two distinct ranges of exactly 20 bytes.

[The selected comparison](../../BtcLean/Impl/ISA/RV64/VerifyBackupSelectedCompare.lean)
admits a reply for every reached call. For every permitted reply,
s0 at EvalScript +6194 is one exactly when HASH160 of the second
unlocking item equals the literal. The checker and witness readback
refer to the same input.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyBackupSelectedCompare`.

[The RV64 decision](../../BtcLean/Impl/ISA/RV64/VerifyBackupSelectedDecision.lean)
consumes the two compared items and writes the Boolean into the stack.
On a mismatch, [the caller](../../BtcLean/Impl/ISA/RV64/VerifyBackupRejectWeight.lean)
releases the active reader and the saved items, if any. It returns zero
with error 11 for either setting of P2SH.

[The four returns](../../BtcLean/Impl/ISA/Spend/KeyHashFlagMismatchFour.lean)
belong to the same transaction, ordered coins, input and flags. For a
transaction in a weight-bounded block, scriptSig must push exactly two
items and the second item's HASH160 must differ from the 20 bytes in
the P2PKH output. WITNESS implies P2SH. Under these hypotheses
`agree_mismatch_four_of_weight` proves that Script rejects, retains
the proof for every permitted service reply, and exhibits return states
for all four clients. Both Core calls restore the saved registers and
return zero with error 11. Both btcd calls return error 63 from
NewEngine for an unexpected witness, or error 21 from Execute after a
successful constructor. No signature verification result is needed.

`PathAudit.lean` checks that both Core witnesses start at the selected
caller's comparison. It rejects a proof that substitutes an isolated
return sequence or runs the clear-flag loop. It also checks the two
btcd paths and both ISA decoders. Replay with
`lake build BtcLean.Impl.ISA.Spend.KeyHashFlagMismatchFour`
and `lake env lean Verification/ISA/PathAudit.lean`.

When the key matches, [the RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifyBackupSelectedEncoding.lean)
pops the true result of EQUALVERIFY and reads CHECKSIG. It builds the
signature push, scans the locking script for that push and frees any
temporary allocation. A twenty-byte signature can equal the hash in
the locking script. The scan then removes that push. Both outcomes
keep the caller's flag word, including the clear CONST_SCRIPTCODE bit.

[RV64 Core](../../BtcLean/Impl/ISA/RV64/VerifyBackupPairPublic.lean)
returns to `0x6200` with its saved registers restored and the
flagged verdict in x10. For two nonempty pushes the four-byte
status at `0x4000` identifies the first failed check. A hash
mismatch gives 11. If the hash matches, a DERSIG violation gives
23. A false CHECKSIG result gives 2, including an unsupported key
shape or a failed parse. Only a true result can reach the witness
check, which gives 42 for an unexpected witness and zero on success.

[The checked return](../../BtcLean/Impl/ISA/RV64/VerifyBackupCompletedItem.lean)
follows the interpreter's result through the stack update and the
release of its saved copy. A false result drops an empty item.
A true result drops the one-byte item after the template tests.

When the length and tag of the key agree and the encoding check
passes, [the RV64 checker](../../BtcLean/Impl/ISA/RV64/VerifyBackupMethodWeight.lean)
keeps the signature's actual method byte. Its transaction and
input come from the selected spend in a weight-bounded block.
For [ordinary signing](../../BtcLean/Impl/ISA/RV64/VerifyBackupRegularResult.lean),
[the writer trace](../../BtcLean/Impl/ISA/RV64/VerifyBackupWriterDigestTrace.lean)
follows both hash rounds.
[SINGLE with no corresponding output](../../BtcLean/Impl/ISA/RV64/VerifyBackupSingleResult.lean)
returns the constant digest. Both paths handle a failed public key
or lax signature parse and all admitted verifier replies under the
existing service contracts and faithful parser representation.

[The RV64 result](../../BtcLean/Impl/ISA/RV64/VerifyBackupMethodResult.lean)
keeps the decision byte at the CHECKSIG continuation, the original
operands, saved registers and witness header. Combining that byte
with the witness condition gives the flagged Script decision.

[Both Core binaries](../../BtcLean/Impl/ISA/Spend/KeyHashFlagDerCore.lean)
return zero with SIG_DER (23) when DERSIG is set and the body before
the hash-type byte fails the strict rule. The theorem uses two complete
pushes, a matching twenty-byte commitment, a selected input in a
weight-bounded block and a coin list in input order. It checks the
public return for every admitted reply and supplies a concrete reached
state for each caller, with the registers restored. An allowed encoding
still needs the signature verifier. Replay this branch with
`lake build BtcLean.Impl.ISA.Spend.KeyHashFlagDerCore` and
`lake env lean Verification/ISA/PathAudit.lean`.

[Both btcd binaries](../../BtcLean/Impl/ISA/Spend/KeyHashDerAgreement.lean)
reject the same spend when WITNESS implies P2SH. With WITNESS set
and a nonempty input witness, `NewEngine` returns error 63 before
CHECKSIG. Otherwise the original signature selects one of the
fifteen errors. [Both executions](../../BtcLean/Impl/ISA/Spend/KeyHashDerTerminal.lean)
return that error for every independent choice of scratch memory
at conversion, allocation and assignment. [GoDer.witness](../../BtcLean/Impl/ISA/Spend/KeyHashDerObserved.lean)
uses the installed images to exhibit a pair of returns.

[All four callers](../../BtcLean/Impl/ISA/Spend/KeyHashDerFour.lean)
observe the same false `scriptCheck` verdict. Core returns zero with
SIG_DER (23) in either case. The four error codes need not agree.
Replay `agree_der_four_of_weight` with
`lake build BtcLean.Impl.ISA.Spend.KeyHashDerFour` and
`lake env lean Verification/ISA/PathAudit.lean`.

The [RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifyUnlockFixture.lean)
places scriptSig at `0x2100`. The page ends at `0x3000`, so its
3,840 available bytes hold two pushes of up to 525 bytes each.
For [P2PKH](../../BtcLean/Impl/ISA/RV64/VerifyKeyHashFixture.lean),
the first two vector slots hold the signature and public key at
the entry to OP_DUP. The cursor at `0x10001` points to OP_HASH160.
This checks the two byte strings before any cryptographic operation.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyKeyHashFixture`.

For a locking program beginning with OP_DUP, the
[RV64 prefix](../../BtcLean/Impl/ISA/RV64/EvalDupPrefix.lean)
leaves the reader empty and the original script end intact.
The [handler entry](../../BtcLean/Impl/ISA/RV64/VerifyUnlockDup.lean)
at `EvalScript + 4600` retains the occupied stack and its entire
unread script suffix. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyUnlockDup`.

The [RV64 unlocking loop](../../BtcLean/Impl/ISA/RV64/VerifyUnlockSequence.lean)
uses the same reader and stack-growth proofs as the locking loop.
It starts with an empty stack. After the first call returns to
`VerifyScript + 224`, the verifier preserves every occupied slot
and its payload through both fills before the locking call.
This path requires a complete scriptSig of nonempty data pushes
within the script and stack limits, with the P2SH copy and
minimal-push policy off. It assumes the caller layout and reached
service contracts. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyUnlockSequence`.

The [RV64 script switch](../../BtcLean/Impl/ISA/RV64/VerifySplitEntry.lean)
returns from the first EvalScript with one pushed item. With
P2SH off it reaches the second call with the same allocation,
the selected witness pointer and the saved caller intact.
The locking script still has to run.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySplitEntry`.

[RV64.VerifySequenceExample.readbacks](../../BtcLean/Impl/ISA/RV64/VerifySequenceExample.lean)
uses the general loop on the same five locking bytes. The reached
allocation calls fix both one-byte payload addresses.
The array begins at `0x9400` and ends at `0x9430`. The caller
returns to `0x6200` after all five deletes. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifySequenceExample`.

[RV64.VerifyPairExample.readbacks](../../BtcLean/Impl/ISA/RV64/VerifyPairExample.lean)
instantiates the RV64 verifier on `01 00 4c 01 01`. The reader uses
`0x5000`. The two payloads at `0x5800` and `0x9600` survive the
move into the array at `0x9400`. The verifier releases both payloads
and that array before returning to `0x6200` with status zero.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPairExample`.

[RV64.VerifyWitness.agrees](../../BtcLean/Impl/ISA/RV64/VerifyWitnessPositive.lean)
checks the same spend with the direct allocation and no-spill
delete responses used by the RV64 replay. The model also supplies
the zero fills. The checked return reaches `0x5000` with a0 set
to one and the status changed from `0xffffffff` to zero. Replay
with `lake build BtcLean.Impl.ISA.RV64.VerifyWitnessPositive`.

For this input [CoreSpendCheck](CoreSpendCheck.lean) compares
each populated interval and entry register in each Core witness
with its own setup, including the static guards, code, stack and
status sentinel. Run `lake env lean --run Verification/ISA/CoreSpendCheck.lean`.

[CoreSpendCheck](CoreSpendCheck.lean) also runs 1,224 cases per ISA with an empty
scriptSig and OP_0 through OP_16 as the scriptPubKey. The cases vary both
storage modes, three flag masks, the error pointer and the witness.
The witness can be absent, empty or a stack containing one empty item.
OP_0 must return false with error 2. Positive constants must return true
with status zero unless witness checking rejects the unexpected item
with error 42.
The [Lean rules](../../BtcLean/Impl/ISA/Spend/Constants.lean) prove
the corresponding Boolean verdicts independently for all consensus flags.

The replay follows both EvalScript calls, GetScriptOp, stack insertion
and cleanup. It supplies successful heap responses and the four
resolved fills on RV64. All cases allocate and free a 24-byte vector. Positive
constants first allocate a byte for the number. The replay checks its
value when the byte is freed before the vector.
The checker rejects missing, reordered or extra calls and checks every
size, allocator link, stack pointer and freed pointer. At each release
it checks the linked bytes of the sized delete entry.

On x86-64, the replay follows the linked operator new through its call
to `0x5a5d8`. It checks the size, return word and saved RBX, supplies a
successful malloc result and follows the allocator's RET. It also checks
both arguments and the return word at each modeled sized delete. These
are finite checks of the allocator and caller with concrete inputs.

On RV64, each case runs
once with a response at operator new and again with the linked operator
new saving and restoring its registers around a synthetic response at
the malloc PLT address `0x616c0`. In the second allocation, both
saves must overwrite the old serializer words. In 102 additional
cases with external scripts and witness checking, the sized delete
response saves its own return link eight bytes below the stack pointer.
For positive numbers this overwrites the old P2SH link. The replay
checks the last delete link, final status, verdict and register frame.
The responses model successful calls. Both sets of verifier proofs
cover all 17 of these one-byte scripts under their stated contracts.

The ELF binder distinguishes three local copies each of the serializer
and move insertion helper by linked address on both architectures.
It reads 108 signed displacements per table and three additional RV64
vector constants from read-only segments. Both dispatch proofs use
[dispatch_offset](../../BtcLean/Impl/ISA/Dispatch.lean) to connect a
four-byte read in the loaded image to its value in the pinned table.

[X86.Eval.jumpNumber](../../BtcLean/Impl/ISA/X86/EvalDispatch.lean)
checks the unsigned index bound and the indirect jump for OP_1NEGATE
and OP_1 through OP_16. The table at `0xc87d58` sends those indices to
`0x829eb8` at zero bias. `callNumber` checks the signed argument, vector
address and pushed link at the serializer. `callMove` starts at that
link and checks the stack pointer argument, vector and new link at the
insertion helper.

[X86.Number.returns_small](../../BtcLean/Impl/ISA/X86/Number.lean)
checks the serializer from entry at `0x829320` through RET for 1 through
16. The 128 bytes below the incoming stack pointer include the nested
return slot, 72 local bytes and six register saves. The allocator must
return accessible fresh storage for the one-byte request, resume at
the pushed address, preserve the SysV callee saves and FS base, and
keep live bytes intact. The proof checks the payload store, sign tests,
vector headers and TLS canary. It derives the returned encoding and
preservation of all other live reads outside the private frame.

[X86.StackMove.returns_first](../../BtcLean/Impl/ISA/X86/StackMove.lean)
checks the first move insertion starting at `0x827ad0`. The stack has
three null pointers. The helper uses 96 bytes below the incoming stack
pointer, including the nested return slot. Under the successful allocation
contract for 24 bytes it installs the source vector in the fresh element,
clears the source, checks the canary and returns to the pushed link.
`Returned.holds` proves that any live payload separate from the two
headers and frame is still readable in the element.

[X86.Eval.Numeric.push](../../BtcLean/Impl/ISA/X86/EvalNumeric.lean)
follows the linked path from the dispatch at `0x829a46` through both
helpers to the stack limit check at `0x82987e`. The theorem covers
OP_1 through OP_16 on an initially empty stack. Both CALL instructions
push their distinct links at the same address. The serializer needs
136 bytes including that word. The second call needs only the upper
104 bytes and carries the new payload byte in its live set. The
allocator can reuse the lower 32 bytes. After the move, the caller
reads the cleared temporary vector and skips its deletion. Both
allocations are still live at this point.

[X86.Eval.limit](../../BtcLean/Impl/ISA/X86/EvalLimit.lean) checks
the combined stack size starting at `0x82987e`. Both architectures
divide by 24 with the same shift and modular inverse. The x86-64
proof uses the [same arithmetic lemma](../../BtcLean/Impl/ISA/RV64/EvalLimit.lean)
for byte distances below 2^63. More than 1,000 items take the error
branch. Otherwise the interpreter increments its 32-bit opcode
position and tests the cursor and conditional depth.

[X86.Eval.returns_last](../../BtcLean/Impl/ISA/X86/EvalSuccess.lean)
starts at that size check with an exhausted script, no open conditionals,
an empty alternate stack and up to 1,000 main-stack elements. It checks
both error-pointer paths and uses the same canary, register restoration
and RET proof as the empty script. It requires an intact save area and
unallocated work vectors.

[X86.Eval.Numeric.returns_push](../../BtcLean/Impl/ISA/X86/EvalPushReturn.lean)
connects the positive constant dispatch to that checked return. The
two helpers leave the caller's return word and all interpreter fields
outside the temporary at offset 352 intact. The opcode counter and
status writes leave both fresh allocations and the stack header
intact. This theorem starts with the last opcode already read.

[X86.Eval.afterRead](../../BtcLean/Impl/ISA/X86/EvalAfterRead.lean)
begins at the return PC of GetScriptOp. For an active base script
with at most 520 bytes of push data and an opcode through OP_16,
the interpreter checks the opcode against OP_PUSHDATA4. The lower
range goes to the minimal-push flag test. The rest enter the table.
`Numeric.returns_afterRead` follows OP_1 through OP_16 from the
reader's successful result to RET.

[X86.Eval.firstIteration](../../BtcLean/Impl/ISA/X86/EvalFirst.lean)
reaches offset 490 from the interpreter entry for any nonempty base
script through 10,000 bytes. The cursor test is shared with the empty
case. It initializes the optional error slot and both execution data
fields. The first iteration starts with an active branch, no open
conditionals, the original flags' minimal-push bit and empty work
vectors. Replay with `lake build BtcLean.Impl.ISA.X86.EvalFirst`.

[X86.Eval.beginLoop](../../BtcLean/Impl/ISA/X86/EvalReaderCall.lean)
checks the seven initialization stores. The interpreter reloads
the script length on each iteration. For either storage layout,
`callReader` checks the computed end pointer, all three argument
addresses and the link to `0x829815` at the pinned load address.
[X86.Eval.readOne](../../BtcLean/Impl/ISA/X86/EvalReader.lean)
follows the linked reader through RET on OP_0 and all opcodes above
OP_PUSHDATA4. Its writes are confined to 96 bytes below the interpreter
stack pointer including the pushed link, plus the four-byte opcode and
eight-byte cursor in the parent frame.

[X86.Eval.firstToken](../../BtcLean/Impl/ISA/X86/EvalProgram.lean)
connects entry to that return. The end pointer, current cursor, opcode,
empty data vector, active branch and saved caller state at offset 533
follow from the original script and arguments. The script can have any
suffix within the base size limit. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalProgram`.

[Numeric.Positive.afterRead](../../BtcLean/Impl/ISA/X86/EvalPositive.lean)
derives the resources for both helper calls from interpreter entry.
The reader uses the upper 96 of the serializer's 136 bytes, including
the eight-byte return link. Each CALL writes a new link to that slot.

[X86.Eval.Numeric.returns_positive](../../BtcLean/Impl/ISA/X86/EvalPositiveReturn.lean)
starts at the linked interpreter with an unallocated stack and a
one-byte base script containing OP_1 through OP_16. It follows both
allocations, the stack limit and the final RET. The two runtime calls
must provide one fresh byte and 24 fresh bytes under the stated frame
contracts. `Success.refines` proves the resulting item agrees with
`Script.eval` for any flags and signature checker. The caller still
has to read that item, check the spend rules and release the buffers.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPositiveReturn`.

[Eval.callNumber](../../BtcLean/Impl/ISA/RV64/EvalDispatch.lean) checks
the indirect jump for OP_1NEGATE and OP_1 through OP_16 and proves the
call arguments at the serializer entry. Index one is OP_RESERVED and
uses a different target. `Eval.callMove` checks the next call from the
serializer return address. Neither call-site theorem assumes a verdict.

[Number.returns_small](../../BtcLean/Impl/ISA/RV64/Number.lean)
proves a finite return for the linked RV64 serializer on inputs 1
through 16. It checks the 144-byte frame, the relocated guard and the
one-byte request at the mapped operator new entry. The runtime must
provide fresh aligned storage, resume at the link and preserve the
ABI registers and live memory. The proof allows any initial byte
there. The linked stores produce a vector with length and capacity
one, holding exactly `ScriptNum.encode n`. The guard check and
compressed return restore the caller.

[StackMove.returns_first](../../BtcLean/Impl/ISA/RV64/StackMove.lean)
checks the first move into a stack with three null pointers. The helper
loads both size constants and requests one 24-byte element at the mapped
operator new entry. Its runtime contract requires a successful, aligned
allocation separate from live memory. The linked stores transfer the
three pointers, clear the old header and install the new stack bounds.
The guard and caller saves survive the 112-byte frame. `Returned.holds`
preserves any live payload outside the frame and both input headers.

[StackItems.Owned.withReader](../../BtcLean/Impl/ISA/Core/StackItemsBuffer.lean)
protects the entire reader allocation during insertion. After insertion
`Owned.afterInsert` restores the separation needed for the next read,
including the new payload. Replay with `lake build BtcLean.Impl.ISA.Core.StackItemsBuffer`.

[StackItems](../../BtcLean/Impl/ISA/Core/StackItems.lean) lists the stack
payloads in push order. Its [append](../../BtcLean/Impl/ISA/Core/StackItemsAppend.lean)
proof accepts either relocated or unchanged earlier headers. Its
[release](../../BtcLean/Impl/ISA/Core/StackItemsRelease.lean) proof
protects the remaining payloads and the entire header allocation.
Replay with `lake build BtcLean.Impl.ISA.Core.StackItemsRelease`.

[StackCopy.returns_growth](../../BtcLean/Impl/ISA/RV64/StackCopyGrowth.lean)
checks the RV64 helper from a full stack of one to 1,000 items.
It allocates 48 bytes per existing item, then the exact new payload
length. It copies one byte inline or uses the resolved memmove.
After relocation the linked delete receives the old base and
24 bytes per old item. The checked return publishes the doubled
capacity and one additional item. The old headers still point to
their original payloads. The caller protects those payloads across
the runtime calls. This helper can append item 1,001. The interpreter
checks the consensus depth limit after insertion.
Replay with `lake build BtcLean.Impl.ISA.RV64.StackCopyGrowth`.

[StackCopy.moveExisting](../../BtcLean/Impl/ISA/RV64/StackCopyRelocate.lean)
checks the RV64 loop for one to 1,000 existing stack items.
The new element receives its end pointer first. Each iteration
copies three pointers to the next 24-byte slot while preserving
the previous slots. The trace stops at offset 230 before releasing
the old allocation. The frame covers the old headers' destinations
and the inserted element. Replay with
`lake build BtcLean.Impl.ISA.RV64.StackCopyRelocate`.

[StackCopy.transferAt](../../BtcLean/Impl/ISA/RV64/StackCopyMove.lean)
joins the inline copy of one byte and the resolved memmove for a
larger element. The preceding constructor places the new header at
the saved offset from the allocation base. Both paths retain the old
range for relocation at offset 196. The caller supplies the separation
of the new header from the source bytes and old stack.
Replay with `lake build BtcLean.Impl.ISA.RV64.StackCopyMove`.

[StackCopy.requestFull](../../BtcLean/Impl/ISA/RV64/StackCopyEntry.lean)
checks the RV64 allocation request when the previous vector is
full. The prologue counts 24-byte headers with the linked reciprocal.
For a depth of one to 1,000 the allocator receives 48 bytes per
existing item. The proof stops at the allocation call and retains
the old cursors. Replay with
`lake build BtcLean.Impl.ISA.RV64.StackCopyEntry`.

[StackCopy.returns_first](../../BtcLean/Impl/ISA/RV64/StackCopy.lean)
checks the separate insertion helper used by OP_0. The stack starts
with three null pointers. The insertion position is null. The helper
checks the same size constants and requests 24 bytes at operator new
with the link at offset 446. The source vector has equal cursors, so
the copy skips the payload allocation. Both relocation loops and the
release of old storage are skipped. The caller gets one empty element,
an unchanged source and its saved registers. Replay with
`lake build BtcLean.Impl.ISA.RV64.StackCopy`.

[Eval.Numeric.push](../../BtcLean/Impl/ISA/RV64/EvalNumeric.lean)
joins the dispatch and both helper returns for OP_1 through OP_16 on
a stack with no storage. The two calls share an allocator entry. Each
contract applies at the reached call with its own size and return PC.
The common live set includes the upper 112 bytes of the 144-byte helper
area. Only the first contract adds its lower 32 bytes. The second
protects the new byte and can reuse the retired serializer slots below
its stack pointer. The interpreter reloads the cleared pointer and skips delete.
At the stack limit check, the stack holds one vector containing exactly
`ScriptNum.encode n`. The trace starts with the opcode in register a1.
The negative-one serializer path and insertion into populated stacks
remain open.

[Eval.limit](../../BtcLean/Impl/ISA/RV64/EvalLimit.lean) proves that
the shift and multiply count 24-byte vectors exactly when the byte
distance fits a signed word. The linked code compares the combined
main and alternate stack lengths with 1000. Both branch destinations
are checked. With room for the result, execution continues at the next
opcode or tests for an unclosed conditional at the end of the script.

[Eval.returns_last](../../BtcLean/Impl/ISA/RV64/EvalSuccess.lean)
starts at this limit check with a final cursor, balanced conditionals
and no storage in the two work vectors. It checks the successful exit,
including the optional four-byte status write and the original caller
return. The proof requires an intact save area and guard. Establishing
those inputs from the start of a nonempty program remains separate.

[Eval.Numeric.returns_push](../../BtcLean/Impl/ISA/RV64/EvalPushReturn.lean)
checks the rest of EvalScript when OP_1 through OP_16 is the final
opcode, the main stack has three null pointers, both work vectors
are unallocated and conditionals are balanced. The theorem accepts
offset 1318 or offset 1322 with the opcode already sign extended in a2.
The allocations preserve the saved caller and the limit
check reloads the same inverse of three as the insertion helper.
The linked code returns true, with the one-element stack intact
after the optional status store. This theorem starts after token
reading. VerifyScript still has to consume the resulting stack.

[Eval.afterRead](../../BtcLean/Impl/ISA/RV64/EvalAfterRead.lean)
starts at offset 400 with a successful return from GetScriptOp. It
checks the payload limit, loads the four-byte opcode, follows the
active base-version branch and proves which side of OP_PUSHDATA4
the opcode takes through OP_16.
[Eval.Numeric.returns_afterRead](../../BtcLean/Impl/ISA/RV64/EvalReadReturn.lean)
uses this to reach 1322 and return through the positive number path.
The reader's output is still a hypothesis at this boundary.

[Eval.stepSeparator](../../BtcLean/Impl/ISA/RV64/EvalSeparatorStep.lean)
starts at offset 400 after a successful OP_CODESEPARATOR read with
empty payload. Base Script is active, constant-script-code policy is
off, the operation count is below 201 and the opcode number is below
10,000. The two stack depths sum to at most 1,000. The next byte
address fits in a word and precedes the end of the script.

The machine increments the count at sp + 72, saves the cursor at
sp + 48 and writes the four-byte opcode number at execution data + 36.
Those are the only writes. At offset 372, the next opcode number,
count and suffix pointer agree with the [independent step](../../BtcLean/Impl/ISA/Spend/Separator.lean).
The byte offset can exceed the opcode number after a push.
[Eval.separatorChecked](../../BtcLean/Impl/ISA/RV64/EvalSeparatorChecked.lean)
also proves that the charged handler reaches offset 5608 above the
combined stack limit. These results assume the reader state and stack
depths. Proving the full stack representation and using the saved
suffix in a signature hash remain open.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalSeparatorStep`.
[CoreSpendCheck](CoreSpendCheck.lean) checks 18 combinations of
counts, positions and depths, including 1,000 and 1,001 items.

[Eval.dispatchOpcode](../../BtcLean/Impl/ISA/RV64/EvalOpcode.lean)
checks all 256 bytes from the return of GetScriptOp at offset 400.
The reader must have succeeded with at most 520 data bytes. The
base-version branch is active, the incoming count is at most 201 and
SCRIPT_VERIFY_CONST_SCRIPTCODE is off for OP_CODESEPARATOR.

| Condition, in test order | Next offset | Count change |
| --- | --- | --- |
| Byte 0 through 78 | 1146, data path | None |
| Byte 79 through 96 | Table target | None |
| Count already 201 | 742, operation limit | Add one |
| Disabled byte | 858, disabled opcode | Add one |
| OP_CODESEPARATOR | 5192, direct handler | Add one |
| Remaining bytes | Table target or default at 840 | Add one |

The only possible memory change is the count at SP + 72. Every path
retains the opcode in a1. On the data and [selector paths](../../BtcLean/Impl/ISA/RV64/EvalNopRoute.lean)
a2 holds the same byte. Only the [separator path](../../BtcLean/Impl/ISA/RV64/EvalSeparator.lean)
may change s9 and s10. The proof stops before the selected branch
executes. It assumes the interpreter frame at reader success.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalOpcode` and
`lake env lean Verification/ISA/PathAudit.lean`. [CoreSpendCheck](CoreSpendCheck.lean)
sets up the return state directly. It checks every opcode at counts
0, 200 and 201, including the destinations, opcode registers and
preservation of the remaining registers outside the scratch set.

[Eval.tableTarget](../../BtcLean/Impl/ISA/RV64/EvalTable.lean)
starts at offset 1322 with a byte from 79 to 255 in a1. For the first
108 values the interpreter loads a signed displacement from the
relocated table. The other 69 take the default branch without a table
read. All targets are even, inside EvalScript and executable for
at least four bytes. Only a3 through a5 can change. This proof starts
after the tests for disabled opcodes and active conditionals.

[Eval.uncountedTarget](../../BtcLean/Impl/ISA/RV64/EvalUncounted.lean)
starts earlier, at the successful reader return in an active base
branch. For bytes 79 through 96, only OP_RESERVED reaches offset
840. The other 17 reach the small number handler at 1420. Both
results stop before executing the selected handler.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalUncounted` and
`lake env lean Verification/ISA/PathAudit.lean`. [CoreSpendCheck](CoreSpendCheck.lean)
also checks all 177 destinations at two load addresses. It decodes
the first instruction at each target and omits the table for the
69 default branches.

[Eval.charge](../../BtcLean/Impl/ISA/RV64/EvalCharge.lean) starts at
the successful reader return in base Script with at most 520 bytes of
data and an opcode above OP_16. The linked code writes the incremented
count to SP + 72 before checking the limit. Count 201 on entry leads
to offset 742. The proof stops at the error branch in this case.

With room for an active OP_NOP, [Eval.nopToLimit](../../BtcLean/Impl/ISA/RV64/EvalNopToLimit.lean)
checks the [range and active-branch tests](../../BtcLean/Impl/ISA/RV64/EvalNopRoute.lean)
and [dispatch entry 18](../../BtcLean/Impl/ISA/RV64/EvalNopJump.lean).
For any combined stack depth at most 1000 with another byte remaining,
[Eval.continueLoop](../../BtcLean/Impl/ISA/RV64/EvalLimitNext.lean)
increments the opcode position. [Eval.nopNext](../../BtcLean/Impl/ISA/RV64/EvalNopNext.lean)
joins these paths to offset 372. Only the operation count changes in
memory. This result covers one iteration after the token read.

[CoreSpendCheck](CoreSpendCheck.lean) also replays the whole RV64
VerifyScript call with an empty scriptSig and OP_NOP repeated 1, 27,
201 or 202 times before OP_1. The first three cases return true with
status zero. The last returns false with status 6 before any allocation.
These are finite checks of the inline and external script layouts.

[Eval.firstIteration](../../BtcLean/Impl/ISA/RV64/EvalFirst.lean)
reaches offset 372 from the linked interpreter entry for nonempty
base scripts of up to 10,000 bytes. External storage adds 29 to
the raw size. Both representations pass the raw limit of 10,029.
The proof covers both status pointer choices, saves the minimal-push
bit and establishes the first cursor, script end, empty work vectors
and original guard and caller saves. It stops before the reader call.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalFirst`.

[Eval.beginLoop](../../BtcLean/Impl/ISA/RV64/EvalReaderCall.lean)
sets up the three reader references and marks the first iteration active.
[Eval.readOne](../../BtcLean/Impl/ISA/RV64/EvalReader.lean) runs from
offset 372 through the linked call and back to offset 400. It computes
the script end from either storage layout. For OP_0 or a byte above
OP_PUSHDATA4 it proves the success word, opcode, one-byte advance and
empty data vector. Only the opcode and cursor can change within the
interpreter frame. Replay with `lake build BtcLean.Impl.ISA.RV64.EvalReader`
and `lake env lean Verification/ISA/PathAudit.lean`.

### RV64 interpreter return for one small constant

[Eval.firstToken](../../BtcLean/Impl/ISA/RV64/EvalProgram.lean)
starts with the caller's prevector and script bytes. For OP_0 and bytes
above OP_PUSHDATA4 it establishes the actual first reader return. The
script can have a suffix within the base size limit. The script bytes
and header avoid execution-data stores, status writes and interpreter
spills. The script bytes also avoid the reader frame. The interpreter
finishes reading the header before the reader saves its registers.
[Positive.afterRead](../../BtcLean/Impl/ISA/RV64/EvalPositive.lean)
shows how the original helper images, jump table, size constants and
empty stack header survive this prefix.

[Eval.readAt](../../BtcLean/Impl/ISA/RV64/EvalReadAt.lean) reconstructs
the prevector and remaining bytes at a later cursor. Repeated calls
require the header to avoid the reader frame too. The opcode position,
operation count and byte offset are separate arguments.

[Eval.afterNops](../../BtcLean/Impl/ISA/RV64/EvalNopPrefix.lean)
starts at EvalScript entry with up to 201 OP_NOPs before OP_0 or any
byte above OP_PUSHDATA4. The script can have an arbitrary suffix within
the 10,000-byte limit. Each [iteration](../../BtcLean/Impl/ISA/RV64/EvalNopData.lean)
uses the original table, size constant and main stack header. It
[preserves the caller and reader inputs](../../BtcLean/Impl/ISA/RV64/EvalNopFrame.lean)
and advances both counters. The result stops just after reading the
next token, before charging or executing it. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalNopPrefix`.

[Numeric.returns_positiveNops](../../BtcLean/Impl/ISA/RV64/EvalPositiveNops.lean)
starts with an unallocated stack and a script consisting of zero to
201 OP_NOPs followed by exactly one OP_1 through OP_16. The interpreter
reads the whole script and the OP_NOP dispatch entry when needed.
It returns true with one encoded number. The proof uses the same two
allocation contracts as a single constant.

After exactly 201 OP_NOPs, [Eval.returns_overCount](../../BtcLean/Impl/ISA/RV64/EvalOverCount.lean)
covers any opcode above OP_16 and any remaining bytes within the base
size limit. The linked code charges the opcode, [reports status 6](../../BtcLean/Impl/ISA/RV64/EvalCountError.lean)
if requested and returns false without requesting an allocation. The
main stack may start at any depth up to 1000. Both branches restore the
caller and check the guard. [Spend.Nops](../../BtcLean/Impl/ISA/Spend/Nops.lean)
proves the matching stack and count error in the independent evaluator.
Both have [verifier proofs](#rv64-verifier-operation-limit) for an
empty unlocking script.

### RV64 verifier operation limit

[Verify.returns_positiveNops](../../BtcLean/Impl/ISA/RV64/VerifyNopSpend.lean)
starts at the linked verifier with an empty scriptSig and a locking
script of zero to 201 OP_NOPs followed by one OP_1 through OP_16.
The [independent verifier](../../BtcLean/Impl/ISA/Spend/PositiveNops.lean)
accepts unless witness enforcement is on and the witness is nonempty.
Core returns the same Boolean and writes status zero or 42 if requested.
The [single-constant proof](../../BtcLean/Impl/ISA/RV64/VerifyPositiveSpend.lean)
supplies the same runtime, flag and caller conditions. The longer path
also requires a readable OP_NOP dispatch slot and script bytes. Both
the script object and data stay live outside the allocation frames.

The [template input](../../BtcLean/Impl/ISA/RV64/VerifyNonmatching.lean)
survives the allocations, temporary stores and helper frames. A single
opcode still needs only its size. For the longer scripts, a leading
OP_NOP rules out both templates. When the flags call for either
[linked test](../../BtcLean/Impl/ISA/RV64/VerifyNonmatchingCalls.lean),
its return follows from the represented bytes. The verifier releases
both allocations, restores the saved registers and preserves the
protected reads through its return.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyNopSpend`.

[Verify.returns_overCount](../../BtcLean/Impl/ISA/RV64/VerifyCountSpend.lean)
starts at the pinned VerifyScript entry. The selected input has an
empty scriptSig and its coin has 201 OP_NOPs followed by a byte above
OP_16. The rest of the script is arbitrary within the 10,000-byte
limit. With SIGPUSHONLY off, both interpreter calls run. The second
uses the [original constant data](../../BtcLean/Impl/ISA/RV64/VerifyCountData.lean)
and returns false before allocating a stack element. Only the four
resolved memset calls need runtime responses.

The [frame proof](../../BtcLean/Impl/ISA/RV64/VerifyCountFrame.lean)
preserves the two empty stacks and the saved caller. The
[failure branch](../../BtcLean/Impl/ISA/RV64/VerifyFailedPk.lean)
bypasses the truth test and both destructor loops. The
[final return](../../BtcLean/Impl/ISA/RV64/VerifyCountFinish.lean)
preserves status 6 when requested, the saved registers and reads
outside the verifier, interpreter, reader and error slot.
[Spend.scriptCheck_overCount](../../BtcLean/Impl/ISA/Spend/OverCount.lean)
rejects for every witness and consensus flag set. The proof uses the
selected scripts, entry memory and access assumptions. It does not
require a representation of witness contents or a signature checker.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyCountSpend`.

[Verify.returns_nopsEmpty](../../BtcLean/Impl/ISA/RV64/VerifyNopsEmpty.lean)
starts with a scriptSig of 1 through 201 OP_NOPs, SIGPUSHONLY off
and an empty scriptPubKey. Both interpreter calls return true.
The caller still gets false with optional status 2 because the
final stack is empty. The selected input fails for every witness.

[RunLoop.returns_run](../../BtcLean/Impl/ISA/Spend/Run.lean)
proves termination by the decrease in remaining script bytes after
each successful token read. Each instantiation supplies its loop
invariant and proves the four cases of exhaustion, a malformed read,
a failed opcode and a successful step. The final instruction must
pass the supplied return decoder and checked step relation.
The rule does not constrain which calls an instantiation permits.
Proofs that count or order those calls still need separate evidence.
[RunNop](../../BtcLean/Impl/ISA/Spend/RunNop.lean) supplies the
independent base steps with separate position and operation counters.
Replay with `lake build BtcLean.Impl.ISA.Spend.RunNop`.

[Eval.returns_nopProgram](../../BtcLean/Impl/ISA/RV64/EvalRunNop.lean)
starts at the linked RV64 EvalScript entry in base mode. With
[NopProgram](../../BtcLean/Impl/ISA/RV64/EvalRunCursor.lean),
a nonempty script can run to exhaustion on OP_NOPs or fail at a
malformed push or the first excess counted opcode. At the limit
a malformed push still fails before the count check. Every edge
is a checked RV64 instruction. The abstract and machine stacks
each satisfy the depth bound. The proof does not relate the
individual stack elements. Its conclusion gives the return value,
status writes, frame and unchanged abstract stack on success.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalRunNop`.

[Eval.returns_nops](../../BtcLean/Impl/ISA/RV64/EvalNops.lean)
checks the last OP_NOP through the balanced exit and clears the
optional error field. The [second call](../../BtcLean/Impl/ISA/RV64/VerifyNopUnlock.lean)
then receives the same witness selection, P2SH bit and empty stack
headers after four resolved zero fills. The token reader uses
112 bytes below the interpreter frame. The binding slot, script
objects, guard, statics and loop constants must survive that use.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyNopsEmpty`
and `lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) checks the second call and
the final return for 1, 28, 29 and 201 OP_NOPs, both P2SH settings
and both forms of the status pointer. The synthetic fills preserve
the retired frame, so the replay checks the actual OP_NOP count
there. The theorem allows that frame to be reused.

[Verify.returns_bothNops](../../BtcLean/Impl/ISA/RV64/VerifyBothNops.lean)
checks the same nonempty scriptSig with 0 through 201 OP_NOPs
followed by OP_1 through OP_16 in scriptPubKey. Each interpreter
starts its own count. With SIGPUSHONLY and CLEANSTACK off, the
selected input passes unless witness enforcement rejects a nonempty
witness. The optional error code is zero or 42. The runtime contracts
cover four fills, two allocations and their matching releases.

[Verify.splitReader](../../BtcLean/Impl/ISA/RV64/VerifyReaderFrame.lean)
separates the reader's 112 scratch bytes from the other writes.
The [entry proofs](../../BtcLean/Impl/ISA/RV64/VerifyReaderInputs.lean)
recover the second call's inputs from permissions and disjointness.
The numeric serializer reserves 144 bytes, including all 112 of
those scratch bytes. The caller keeps its protected reads through
the verifier's final return.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyBothNops` and
`lake env lean --run Verification/ISA/CoreSpendCheck.lean`. The
16 paired cases include 201 OP_NOPs on each side. The synthetic
runtime lets the replay inspect each count just after its call.

[Verify.unlock_numeric](../../BtcLean/Impl/ISA/RV64/VerifyNumericUnlock.lean)
places OP_1 through OP_16 in scriptSig after 0 through 201 OP_NOPs
with SIGPUSHONLY off. Two zero fills and two allocations lead to
the first interpreter return at VerifyScript offset 224. The stack
contains one 24-byte vector holding a one-byte number. Its contents
agree with the independent base evaluator for every checker. The
witness selection, saved registers, empty copy and protected reads
are still available before the verifier inspects the P2SH flag.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyNumericUnlock`.
[CoreSpendCheck](CoreSpendCheck.lean) checks 34 cases through this
return. It reads the stack header, item pointers, encoded byte,
operation count and optional status.

[Verify.passStack](../../BtcLean/Impl/ISA/RV64/VerifyPassStack.lean)
starts at that return address with P2SH off, the live verifier
arguments, saved frame and loaded stub. It reaches the second
interpreter with the same two vector headers, witness selection
and protected memory. This works for any stack contents. The
two resolved zero fills may overwrite the child frame. The
entry conditions must be established again after allocation.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPassStack`.
In 22 of the numeric unlocking cases the replay also checks both
headers and the encoded item at the second call. It runs the empty
locking script through both releases and final acceptance.

[Verify.reachPkNumeric](../../BtcLean/Impl/ISA/RV64/VerifyPassNumber.lean)
connects these results from the start of VerifyScript. P2SH and
SIGPUSHONLY are off. The caller keeps the verifier text, memset
stub and binding slot live and separate from the numeric scratch
space, interpreter, caller frame and optional status. The proof
derives the next call's inputs from those entry conditions.
It checks that the byte and its vector remain at the two addresses
returned by the allocator. The byte agrees with base evaluation
for every checker. Nothing about the final verdict is assumed.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPassNumber`
and `lake env lean Verification/ISA/PathAudit.lean`.

[Verify.returns_numericEmpty](../../BtcLean/Impl/ISA/RV64/VerifyNumericSpend.lean)
proves the return from VerifyScript for the selected input and
ordered coins. Its scriptSig has 0 through 201 OP_NOPs followed
by OP_1 through OP_16. The spent coin has an empty scriptPubKey.
P2SH, WITNESS, SIGPUSHONLY and CLEANSTACK are off. The second
interpreter leaves the original number in place. The verifier
reads it, skips both template calls and returns the independent
[Script verdict](../../BtcLean/Impl/ISA/Spend/NumericEmpty.lean)
with status zero if requested.

[Legacy](../../BtcLean/Impl/ISA/RV64/VerifyLegacy.lean) spells out
which code, import slot, guards, length and caller bytes stay live
across allocation. The runtime supplies four zero fills and two
allocations. [ReleaseInput](../../BtcLean/Impl/ISA/RV64/VerifyFinishNumber.lean)
requires two matching releases at the reached destructor. The proof
checks the original return address, saved registers and protected
caller reads. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyNumericSpend` and
`lake env lean --run Verification/ISA/CoreSpendCheck.lean`.

[Verify.evaluateNops](../../BtcLean/Impl/ISA/RV64/VerifyStackNops.lean)
accepts a main stack with 0 to 1,000 elements at either interpreter
call. The proof uses the distance between the two vector cursors
to count the elements. One through 201 OP_NOPs leave the headers
and all reads outside the frames and status slot unchanged.

[Verify.returns_numericNops](../../BtcLean/Impl/ISA/RV64/VerifyInheritedSpend.lean)
uses this result with the number left by scriptSig. Under the same
flag restrictions as `returns_numericEmpty`, scriptPubKey now
contains 1 to 201 OP_NOPs. Its [object, bytes, reader and dispatch
data](../../BtcLean/Impl/ISA/RV64/VerifyInheritedInputs.lean)
stay live through the first call. The second token reader reuses
the insertion helper's 112-byte frame. The allocator has already
kept that frame separate from both allocations. After the second
call the verifier tests the original byte, releases both objects
and returns the [selected verdict](../../BtcLean/Impl/ISA/Spend/NumericNops.lean).

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyInheritedSpend`
and `lake env lean --run Verification/ISA/CoreSpendCheck.lean`.
The 16 additional cases cross both prevector storage layouts
and include 201 OP_NOPs on each side. They inspect the first
return, second entry and second return before checking cleanup.

With P2SH enabled, Core saves the main stack before running the
locking script. [Verify.requestStackCopy](../../BtcLean/Impl/ISA/RV64/VerifyCopyRequest.lean)
checks the two spills and size test at the first interpreter
return. For 1 through 1,000 items the request size is 24 times
the depth. Those bytes hold the new vector headers.

[Verify.reachCopyNumber](../../BtcLean/Impl/ISA/RV64/VerifyCopyNumber.lean)
starts at VerifyScript with SIGPUSHONLY off and the same numeric
scriptSig. It reaches the loaded operator new entry with a return
link at offset 748 and size 24. The original byte, vector and
selected witness survive. This result stops before the allocator
responds. Copying the payload and releasing the saved stack remain
open. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyCopyNumber`
and `lake env lean --run Verification/ISA/CoreSpendCheck.lean`.
The 12 P2SH cases check the size, source, link, stack pointer,
saved flag and both vector headers.

[Verify.startCopyPayload](../../BtcLean/Impl/ISA/RV64/VerifyCopyStart.lean)
starts at the return to offset 748. For a first element of 1 to
520 bytes the verifier saves the new vector address, clears its
first header and asks for exactly the payload size. The second
request has a return link at offset 772.

[Verify.reachCopyPayload](../../BtcLean/Impl/ISA/RV64/VerifyCopyPair.lean)
connects that request to the numeric input. After the two fills
and three allocations the original number still occupies its
first vector. The verifier now requests one byte. During allocation,
[betweenCalls](../../BtcLean/Impl/ISA/RV64/VerifyCopySource.lean)
lets the runtime use the retired interpreter frame while protecting
the caller and the original allocations. Fresh storage must still
avoid the frame because the locking script will use it again.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyCopyPair` and
`lake env lean --run Verification/ISA/CoreSpendCheck.lean`. In the
12 P2SH cases the linked operator new uses two slots below the
caller's stack pointer. The replay checks both saves and the
clearing of three initially nonzero pointers before the second
request. The two proofs stop before the payload allocation returns.

[Verify.saveNumber](../../BtcLean/Impl/ISA/RV64/VerifyCopyNumberSaved.lean)
follows the response through the inline copy and all three writes to
the saved stack header. For up to 201 NOPs and OP_1 through OP_16 in
the input script, the verifier reaches offset 254 with two stacks in
separate allocations. Both hold the input number, the P2SH bit remains
set and the chosen witness survives. This uses four allocation
responses in all. The last one supplies one byte clear of both headers,
the source byte and both frames. The checked execution ends before
the locking script setup. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyCopyNumberSaved`.

The 12 P2SH replays in `CoreSpendCheck.lean` continue to the second
interpreter entry. They check both stacks, the copied byte and an
adjacent marker to catch an over-wide store.

[Verify.returnSavedNumber](../../BtcLean/Impl/ISA/RV64/VerifySavedReturn.lean)
follows the next two zero fills and the second interpreter call.
The locking script consists of one through 201 OP_NOPs. The linked
interpreter returns success at offset 328, leaving the original and
saved numbers intact. The source agrees with the independent input
evaluation. The final stack test, P2SH template check and cleanup
follow this return.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySavedReturn` and
`lake env lean --run Verification/ISA/CoreSpendCheck.lean`. The four
additional P2SH cases check the two stacks before and after locking
scripts of 1, 28, 29 and 201 bytes.

[Verify.decideSavedNumber](../../BtcLean/Impl/ISA/RV64/VerifySavedDecision.lean)
checks the truth test and the P2SH call. The locking OP_NOPs fail
the template check even at length 23. When witness enforcement is
on, the linked witness predicate also fails, so a nonempty witness
selects the unexpected-witness error. Otherwise the verifier takes
the success branch. [The independent proof](../../BtcLean/Impl/ISA/Spend/SavedNops.lean)
derives the same result from the selected coin, input and witness.
The two vector headers and both serialized numbers survive the
template calls. The decision precedes the status write, sized
deletes and final return.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySavedDecision`.

[Verify.publishSaved](../../BtcLean/Impl/ISA/RV64/VerifyVerdict.lean)
writes status zero or 42 when an error slot is supplied. With a
single saved element and an empty temporary witness program, the
destructor receives the two cursors and a byte capacity of 24.
[Verify.releaseSaved](../../BtcLean/Impl/ISA/RV64/VerifySavedRelease.lean)
checks the two calls to sized delete with links at offsets 402 and
424. The responses must preserve the source bytes specified by the
caller. The main destructor starts at offset 424.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySavedRelease`.
[CoreSpendCheck](CoreSpendCheck.lean) checks all four delete
arguments and links in order, then checks the status, verdict and
caller registers. Four additional 23-byte locking scripts exercise
the P2SH length test with both witness outcomes and an omitted
error output.

[Verify.returns_savedNops](../../BtcLean/Impl/ISA/RV64/VerifySavedSpend.lean)
starts at the linked RV64 VerifyScript entry. The unlocking script
has zero to 201 OP_NOPs followed by OP_1 through OP_16. The locking
script has one to 201 OP_NOPs. P2SH is enabled, so the verifier saves
the stack even though the locking bytes cannot match a P2SH template.
An unexpected witness yields status 42 and rejection. Otherwise
the call succeeds with status zero. Under the stated memory,
memset, allocation and sized delete contracts, the proof checks
both evaluations, all four delete calls, the optional status,
caller registers and protected reads through the final return.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySavedSpend`.

The [empty locking case](../../BtcLean/Impl/ISA/RV64/VerifySavedEmpty.lean)
shares the template tests with the OP_NOP case. Only the prevector
size is needed for an empty script. The
[closed OP_1 example](../../BtcLean/Impl/ISA/RV64/VerifySavedWitness.lean)
uses the same transaction as x86-64. The RV64 replay swaps the
script arguments, enables P2SH and checks four fills, the two pairs
of allocations, both stacks and the four deletes through RET.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifySavedWitness`.

[Verify.returns_opcodeFailure](../../BtcLean/Impl/ISA/RV64/VerifyOpcodeFailure.lean)
checks the first nonempty script with SIGPUSHONLY off. It covers
0 through 201 OP_NOPs followed by any of 140
[failing opcodes](../../BtcLean/Impl/ISA/Spend/OpcodeFailure.lean)
and an arbitrary suffix within 10,000 bytes. It needs readable
script storage, the original dispatch and depth constants, and
read permission for the selected table entry if dispatch uses it.

[Eval.handlerAfterNops](../../BtcLean/Impl/ISA/RV64/EvalNopHandler.lean)
uses the actual count and position. After 201 OP_NOPs a counted
opcode fails with status 6 before the disabled test or table load.
OP_RESERVED is uncounted and still reports 15. With room to
execute, the [handlers](../../BtcLean/Impl/ISA/RV64/EvalOpcodeFailure.lean)
report 16 for the 15 disabled bytes, 15 for the 75 invalid or
VERIF bytes, 17 for 48 empty stack operations, 3 for OP_RETURN
and 15 for base OP_CHECKSIGADD. In each case the
[independent evaluator](../../BtcLean/Impl/ISA/Spend/Nops.lean)
rejects the same selected input.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyOpcodeFailure`
and `lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) exercises each opcode after
one OP_NOP and four additional cases at counts 200 and 201 in
both script positions.

[Eval.readerAfterNops](../../BtcLean/Impl/ISA/RV64/EvalNopCursor.lean)
checks a loop through up to 201 OP_NOPs in base mode. It reaches
the reader with the remaining bytes, original end pointer, saved
guard, counters and disabled opcode mask. The remaining script may
start with any byte, including a truncated length or payload.

[Verify.returns_malformedNops](../../BtcLean/Impl/ISA/RV64/VerifyMalformedNops.lean)
uses that loop for the first nonempty script with SIGPUSHONLY off,
at most 10,000 bytes, readable script storage and the original
dispatch and stack depth constants. A failed token read after the
prefix rejects the selected input and reports 15 when requested.
Even after 201 OP_NOPs the interpreter reads the token before it
can charge another operation. A 202nd OP_NOP instead reaches the
count limit before any later malformed push.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyMalformedNops`
and `lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) checks prefixes of 1, 2, 201
and 202 OP_NOPs at both script positions. The last case is a
control for the count error.

[Verify.returns_direct](../../BtcLean/Impl/ISA/RV64/VerifyDirect.lean)
checks OP_RETURN and OP_CHECKSIGADD at the start of the first
nonempty script, with SIGPUSHONLY off and at most 10,000 bytes.
[Verify.reachFirst](../../BtcLean/Impl/ISA/RV64/VerifyFirst.lean)
selects the scriptSig object after two zero fills or the scriptPubKey
object after an empty scriptSig and four zero fills. Both scripts run
in base mode.

The [linked interpreter](../../BtcLean/Impl/ISA/RV64/EvalDirect.lean)
returns false with optional status 3 for OP_RETURN or 15 for
OP_CHECKSIGADD. The latter checks the signature version first.
The [independent interpreter](../../BtcLean/Impl/ISA/Spend/DirectError.lean)
rejects the same input before reading any following bytes or
checking signatures. This claim does not cover tapscript execution.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyDirect` and
`lake env lean Verification/ISA/PathAudit.lean`. The 16 additional
[replay cases](CoreSpendCheck.lean) check both script positions,
both layouts and both forms of the error pointer.

[Verify.returns_badUnlock](../../BtcLean/Impl/ISA/RV64/VerifyBadUnlock.lean)
starts at the Core RV64 verifier with a nonempty unlocking script of
at most 10,000 bytes and SIGPUSHONLY off. The [first interpreter call](../../BtcLean/Impl/ISA/RV64/VerifyEmpty.lean)
uses the scriptSig object after two resolved memset calls. It returns
false for any of these [initial failures](../../BtcLean/Impl/ISA/Spend/BadUnlock.lean).

| First token in scriptSig | Status if requested |
| --- | --- |
| A truncated push | 15 |
| One of 15 disabled opcodes | 16 |
| One of 75 invalid or VERIF bytes | 15 |
| One of 48 operations that need a main stack item | 17 |

The [first return](../../BtcLean/Impl/ISA/RV64/VerifyFailedSig.lean)
resumes at offset 224 and branches past the locking script. The
verifier restores its caller without a second EvalScript call. The
spent script and witness are arbitrary in the selected input's
Script verdict. The first script's data must be readable. The proof
also requires the linked table, read access to the selected entry
when in range above OP_PUSHDATA4 and a readable depth multiplier.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyBadUnlock` and
`lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) runs 584 failures in each of
scriptSig and scriptPubKey. It varies storage layout and the status
pointer, checks the saved registers, and distinguishes one interpreter
call and two fills from two calls and four fills.

[Verify.returns_underflow](../../BtcLean/Impl/ISA/RV64/VerifyStackSpend.lean)
checks a family of Core RV64 failures from VerifyScript entry. The
unlocking script is empty, SIGPUSHONLY is off and the locking script
has at most 10,000 bytes. Its first opcode is one of the 48
[listed operations](../../BtcLean/Impl/ISA/Spend/Underflow.lean).
The selected input fails for every suffix and witness. The verifier
restores the caller and records status 17 if requested. Only the four
resolved memset calls need external responses. In particular, the
OP_CHECKSIG and OP_CHECKSIGVERIFY cases fail before checking a signature.

The [interpreter](../../BtcLean/Impl/ISA/RV64/EvalStackError.lean)
preserves the empty stack header from the call through dispatch.
The [RV64 OP_DUP return](../../BtcLean/Impl/ISA/RV64/EvalDupReturn.lean)
joins both copies to the [delete request](../../BtcLean/Impl/ISA/RV64/EvalDupDelete.lean).
The request names the temporary allocation and its exact capacity.
Both live items survive the response. The interpreter checks depth
two and the saved guard before returning success. A false top item
can still fail the verifier's later truth test.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalDupReturn`.

The [RV64 interpreter](../../BtcLean/Impl/ISA/RV64/EvalDupInvoke.lean)
passes its local copy at `sp + 648` to the existing
[growth helper](../../BtcLean/Impl/ISA/RV64/EvalDupInsert.lean).
The helper moves the first header, appends a second item with
its own buffer, and returns to `EvalScript + 4752`. At that point
the [two slots](../../BtcLean/Impl/ISA/RV64/EvalDupGrown.lean)
contain equal bytes. The handler still owns the temporary.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalDupGrown`.

The [RV64 second opcode read](../../BtcLean/Impl/ISA/RV64/EvalDupRead.lean)
uses the post-growth heap. OP_DUP preserves the active condition
in `x24` and the three reader references across both copies and
the release. The linked reader consumes OP_HASH160 and returns
with the original mask, exit frame and count of one. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalDupRead`.

The [full RV64 OP_DUP step](../../BtcLean/Impl/ISA/RV64/EvalDupStep.lean)
starts at the handler with a full array of 1 to 999 items. With
an unread suffix and the stated runtime responses, it doubles
capacity, appends one independent copy and returns to `EvalScript + 372`.
The [depth check](../../BtcLean/Impl/ISA/RV64/EvalDupLoop.lean)
leaves the cursor on the first unread byte and the operation
count and position at one. The releases retire the old array
and the temporary. Replay with `lake build BtcLean.Impl.ISA.RV64.EvalDupStep`.

The [full stack proof](../../BtcLean/Impl/ISA/RV64/EvalDupTop.lean)
checks the same copy for an arbitrary final slot. The array is
16-byte aligned. Each 24-byte header has 8-byte alignment, which
suffices for its three loads. At growth entry every old payload,
the unread suffix and the operation count survive. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalDupTop`.

The [path to the growth helper](../../BtcLean/Impl/ISA/RV64/EvalDupPath.lean)
joins the allocation and copy blocks on a full one-slot stack.
The temporary has its own fresh buffer. The [copy](../../BtcLean/Impl/ISA/RV64/EvalDupCopy.lean)
writes the original bytes, and [publishing the end](../../BtcLean/Impl/ISA/RV64/EvalDupFilled.lean)
leaves those bytes intact. The new vector and the original slot
are both readable at the linked call. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalDupPath`.

For a live top item, the [RV64 OP_DUP handler](../../BtcLean/Impl/ISA/RV64/EvalDupRequest.lean)
reads the last slot and requests its exact payload length.
The [temporary](../../BtcLean/Impl/ISA/RV64/EvalDupPrepare.lean)
starts at frame offset 648. Core [copies one byte inline](../../BtcLean/Impl/ISA/RV64/EvalDupTransfer.lean)
or calls memmove. Both continuations advance the temporary's
end before the [growth call](../../BtcLean/Impl/ISA/RV64/EvalDupGrowCall.lean)
when the stack is full. The [release](../../BtcLean/Impl/ISA/RV64/EvalDupRelease.lean)
passes the temporary to sized delete. Its continuation jumps to
the common depth check. These separate block proofs take each
call's returned state as input.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalDupRelease`.

The [24 linked handlers](../../BtcLean/Impl/ISA/RV64/EvalStackHandlers.lean)
compare the two vector pointers or check their byte distance against
a minimum. Some also load the depth multiplier. Its address must be
readable. The loaded value has no effect on this failure.

The handlers use [rv_window](../../BtcLean/Impl/ISA/RV64/BlockWindow.lean)
to take up to 64 bytes from the current PC. Lean verifies the slice
against the loaded symbol, then checks that the decoder finds a
complete block within those bytes. The block rule still checks
permissions and stops at stores. A longer block needs a larger
region or the full symbol rule.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyStackSpend`
and `lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) runs 192 cases with optional
status output, inline one-byte scripts and indirect scripts whose
suffix ends in a truncated push.

[Verify.returns_invalid](../../BtcLean/Impl/ISA/RV64/VerifyInvalidSpend.lean)
checks the selected input from Core RV64 VerifyScript entry to return.
With an empty scriptSig and SIGPUSHONLY off, a locking script of at
most 10,000 bytes fails with optional status 15 when its first byte
is OP_RESERVED, OP_VER, OP_VERIF, OP_VERNOTIF, OP_RESERVED1, OP_RESERVED2
or any byte from 187 to 255. The [base interpreter](../../BtcLean/Impl/ISA/Spend/Invalid.lean)
rejects before examining the suffix or the witness.

[Dup.enter](../../BtcLean/Impl/ISA/RV64/EvalDupEntry.lean) follows
the one-byte script through the RV64 reader and dispatch table
entry 39. [handlerAtWithCursor](../../BtcLean/Impl/ISA/RV64/EvalFirstHandler.lean)
preserves the next byte and condition depth through the charge.
The earlier handler theorem projects the same checked path.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalDupEntry`.

[Eval.firstHandler](../../BtcLean/Impl/ISA/RV64/EvalFirstHandler.lean)
connects the first token read and the active selector from interpreter
entry. It covers every byte above OP_PUSHDATA4 except OP_CODESEPARATOR.
OP_RESERVED leaves the operation count unchanged. The other 74 bytes
in the rejection proof cost one operation each. The six named bytes
use the linked table. The default branch for undefined bytes needs
no table read. Both reach the [same error code](../../BtcLean/Impl/ISA/RV64/EvalInvalidError.lean)
at offset 840. Four resolved memset calls require responses.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyInvalidSpend`
and `lake env lean Verification/ISA/PathAudit.lean`.
[CoreSpendCheck](CoreSpendCheck.lean) runs 300 cases with inline and
indirect storage, varying the error pointer and including a later
truncated push in the indirect script.

[Verify.returns_disabled](../../BtcLean/Impl/ISA/RV64/VerifyDisabledSpend.lean)
starts at VerifyScript with an empty scriptSig, SIGPUSHONLY off and a
locking script of at most 10,000 bytes. When the first opcode is disabled,
Core returns false with status 16 if requested. No witness or signature
check can change that result. The [independent proof](../../BtcLean/Impl/ISA/Spend/Disabled.lean)
uses the selected transaction input and its ordered spent coin.

The [loop prelude](../../BtcLean/Impl/ISA/RV64/EvalReaderCall.lean)
builds the mask at SP + 64. The [reader](../../BtcLean/Impl/ISA/RV64/EvalProgram.lean)
leaves it intact. After charging one operation, the [range and bit tests](../../BtcLean/Impl/ISA/RV64/EvalMask.lean)
select exactly the 15 bytes that Lean disables. The bit test precedes
the conditional check. The [interpreter](../../BtcLean/Impl/ISA/RV64/EvalDisabled.lean)
reports the error and returns through the same cleanup as an operation
count failure. The verifier needs responses only at four resolved memset calls.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyDisabledSpend` and
`lake env lean Verification/ISA/PathAudit.lean`. [CoreSpendCheck](CoreSpendCheck.lean)
runs 60 cases. For each byte it varies the error pointer and tests
both an inline script with no suffix and external storage with a
truncated push later in the script.

[Verify.returns_malformed](../../BtcLean/Impl/ISA/RV64/VerifyMalformedSpend.lean)
also starts at VerifyScript with an empty scriptSig and SIGPUSHONLY
off. The locking script is at most 10,000 bytes and the first
`Token.read` fails. This covers truncated length fields and short
payloads for direct pushes and all three PUSHDATA widths. The
[linked reader](../../BtcLean/Impl/ISA/RV64/EvalReaderFailed.lean)
updates the cursor, marks the opcode invalid and leaves the data
vector empty. The [interpreter](../../BtcLean/Impl/ISA/RV64/EvalMalformed.lean)
returns false with status 15 if requested. The verifier preserves
that error and restores its caller. Only four resolved memset calls
need runtime responses. The independent [scriptCheck proof](../../BtcLean/Impl/ISA/Spend/Malformed.lean)
uses the selected input and coin. Witness data and signature checks
are unreachable on this path.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyMalformedSpend`.
The executable check in [CoreSpendCheck.lean](CoreSpendCheck.lean)
also tries eight truncated scripts in both storage modes, with and
without an error slot.

### RV64 interpreter return for a positive constant

[Eval.Numeric.returns_positive](../../BtcLean/Impl/ISA/RV64/EvalPositiveReturn.lean)
checks one complete call from EvalScript entry through its decoded
return when the script consists of a single OP_1 through OP_16. The
caller supplies an unallocated stack, initialized guards, both helper
images and space for 1,744 interpreter bytes and 144 helper bytes.
The runtime must satisfy two reached operator new requests. The first
returns one fresh byte and the second returns a 24-byte vector header
while preserving the first byte. The instructions construct the encoded
number, perform the stack checks and return success with one element.
`Success.refines` shows this is the stack returned by `Script.eval`
for any choice of signature checker and flags.
Other live reads outside the frames and stack header see only the
specified execution-data and status writes.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPositiveReturn` and
`lake env lean Verification/ISA/PathAudit.lean`.

[Eval.Copy.returns_zero](../../BtcLean/Impl/ISA/RV64/EvalCopyReturn.lean)
checks the linked interpreter for OP_0 with MINIMALDATA off.
[Copy.ready](../../BtcLean/Impl/ISA/RV64/EvalCopyReady.lean) follows
the first token read and recovers the pointer to the empty vector
at stack offset 312. The [insertion proof](../../BtcLean/Impl/ISA/RV64/EvalCopyInsert.lean)
uses one fresh allocation of 24 bytes. The reader and copy helper
share 112 bytes below the interpreter frame. The [return path](../../BtcLean/Impl/ISA/RV64/EvalCopyCall.lean)
starts at offset 1376, rejoins the limit test at offset 484 and
reuses the cursor test at offset 508. The interpreter returns true
with one empty element, as `Script.eval` requires. The proof also
checks the original caller saves and effects on disjoint live memory.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalCopyReturn`.

[Eval.Payload.first](../../BtcLean/Impl/ISA/RV64/EvalPayloadFirst.lean)
starts at the same interpreter entry with any represented base script
within the size limit whose first token has a nonempty payload.
The [input conditions](../../BtcLean/Impl/ISA/RV64/EvalPayloadInputs.lean)
reserve both frames, the script, guard and reader code across the
allocation. The [checked reader](../../BtcLean/Impl/ISA/RV64/EvalPayloadRead.lean)
reaches the mapped operator new with the exact payload length and
installs its actual return pointer. The runtime supplies fresh
readable and writable memory and preserves the ABI and live bytes.
There is no old buffer to delete.

For a push through 520 bytes with MINIMALDATA off and an unallocated
main stack, [Payload.ready](../../BtcLean/Impl/ISA/RV64/EvalPayloadCall.lean)
checks the dispatch and the stack copy call. The proof ends at the
helper entry with the stack, null insertion position and populated
source vector in the three argument registers. It permits an arbitrary
suffix. Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadCall`.

[StackCopy.returns_payload](../../BtcLean/Impl/ISA/RV64/StackCopyReturn.lean)
checks the helper separately from entry through return. A live source
of 1 to 520 bytes goes into an initially unallocated stack.
The two [operator new calls](../../BtcLean/Impl/ISA/RV64/StackCopyAlloc.lean)
request a 24-byte vector and a separate allocation of the exact
payload length. The second protects the first allocation. The helper
copies one byte inline and reaches the linked memmove stub for longer
payloads.

The extractor checks the undefined `memmove@GLIBC_2.27` symbol and
the relocation for jump slot `0xd04108`. [Memmove.arrives](../../BtcLean/Impl/ISA/RV64/Memmove.lean)
checks the 16 bytes at `0x615d0` and follows the resolved target,
relocating the stub and slot together. The [library contract](../../BtcLean/Impl/ISA/RV64/MemmoveRuntime.lean)
copies a live, readable source to a separate writable destination,
returns that pointer and preserves the saved registers and live
memory. Bytes outside the live set and destination are unconstrained.
The helper [publishes the element](../../BtcLean/Impl/ISA/RV64/StackCopyPublish.lean),
checks its saved guard and returns with the payload intact. Replay
with `lake build BtcLean.Impl.ISA.RV64.StackCopyReturn`.

The [executable checks](CoreSpendCheck.lean) run the linked operator
new with a synthetic malloc result and supply the bulk copy only at
the resolved library entry. They leave an incomplete token after
the push and check the cursor, both buffers, stack headers and
restored caller in 14 cases across the four length encodings.

[Payload.returns_push](../../BtcLean/Impl/ISA/RV64/EvalPayloadPush.lean)
starts at the copy return at offset 1376. With one stack element,
an empty alternate stack, balanced conditionals and no script left,
the interpreter sets the optional success status. Its [release](../../BtcLean/Impl/ISA/RV64/EvalPayloadRelease.lean)
passes the non-null reader pointer and the capacity from its header
to the linked sized delete. The contract allows changes to volatile
registers and freed memory. It preserves the caller's live bytes and
returns to offset 606. The linked epilogue checks the guard, restores
the saved registers and returns true. This is interpreter success.
VerifyScript must still test the top element, including negative zero.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadPush`.
Another 28 executable cases end at the push and vary the status pointer.
The delete response overwrites the reader buffer and spills its link
at `sp - 8`, replacing the copy helper's saved link. Each case checks
that spill, the retained stack bytes and both headers after return.

[Payload.returns_excess](../../BtcLean/Impl/ISA/RV64/EvalPayloadExcess.lean)
checks the first excess push on RV64. `firstExcess` also permits
more complete pushes after the error. The interpreter stops at
depth 1,001 and keeps the published headers and payloads intact
when it releases the reader. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalPayloadExcess`.

The [RV64 dispatch invariant](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequencePosition.lean)
counts the opcodes executed in this invocation separately from
the occupied slots. Both spare and full insertions check the
stack limit against the latter. Starting empty recovers the
original rule. The audit checks each specialization and the
direct call edges of the shared insertion proof.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFinish`.

[The RV64 locking push](../../BtcLean/Impl/ISA/RV64/EvalSplitReturn.lean)
protects the earlier items during the first read at position zero.
It doubles capacity and appends one payload under the
[reached service contracts](../../BtcLean/Impl/ISA/RV64/EvalSplitRuntime.lean).
The checked return includes the reader release and caller frame.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalSplitReturn`.

[Payload.returns_sequence](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequence.lean)
proves that the RV64 locking interpreter returns one header per
nonempty push. The proof inducts over the remaining tokens. The
last iteration reaches the balanced exit and releases the reader.
`Sequence.Success.refines` identifies the complete stack with
the independent base evaluator. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalPayloadSequence`.

[Sequence.linkedResponse](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequenceAllocator.lean)
checks the RV64 operator new call at a spare insertion. The linked
wrapper saves s0 and ra in the sixteen bytes below sp. A modeled
malloc supplies a fresh non-null pointer. The wrapper reloads both
words and returns to the interpreter. The proof covers this call.
It leaves the general allocator contract explicit. Replay with
`lake build BtcLean.Impl.ISA.RV64.EvalPayloadSequenceAllocator`.

[Sequence.Runtime](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequenceRuntime.lean)
uses the same token list as the entry proof. The first allocation
uses the first payload length. At each later request, the loop
proves that the existing stack holds exactly the preceding payloads.
The next push determines whether to grow the reader or copy more
than one byte. Neither service supplies a token or a verdict.

[Sequence.Current.read](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequenceCurrent.lean)
reads another token at +372. The vector end tracks the new payload
length even if the reader keeps a larger allocation.
[Current.insert](../../BtcLean/Impl/ISA/RV64/EvalPayloadSequenceInsert.lean)
checks the two insertion paths against the same ordered stack.
The capacity of each allocation stays separate from its used length.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime`.

[Payload.fullPush](../../BtcLean/Impl/ISA/RV64/EvalPayloadFull.lean)
uses the growth helper at a full stack and rejoins the depth check.
Both insertion paths preserve the chronological list of payloads.
With a nonempty suffix, `advancePush` increments the opcode position
and returns to +372. Exhaustion with balanced conditionals reaches
+11122. Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadFullLoop`.

[Payload.sparePush](../../BtcLean/Impl/ISA/RV64/EvalPayloadSpare.lean)
starts after the reader with a nonempty stack and a spare header.
The proof checks the allocation and either an inline byte copy or
the resolved memmove. Earlier headers and live payloads survive.
With MINIMALDATA off and an empty alternate stack, `spareLimit`
reaches +508 when the depth fits and +5608 at depth 1,001.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSpare`.

[Payload.returns_pair](../../BtcLean/Impl/ISA/RV64/EvalPayloadPairReturn.lean)
checks two complete nonempty pushes of 1 to 520 bytes with minimal
data policy off. Both stack entries survive the reader release.
The checked call frees the larger of the two lengths in bytes.
The returned array lists the first push first. The independent
evaluator lists the last push first, at the top. EvalScript returns
success even for a false top item. VerifyScript tests its truth later.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadPairReturn`.

[Payload.returns_single](../../BtcLean/Impl/ISA/RV64/EvalPayloadReturn.lean)
connects those paths from the linked interpreter entry through its
return. The represented base script must consist of exactly one
successful push of 1 to 520 bytes. Its length must fit the script
limit, MINIMALDATA must be off and the main stack must start without
storage. `Success.refines` checks that the bytes in the returned
element equal the independent base evaluator's stack for the same
script. The result covers direct pushes and PUSHDATA1, 2 and 4.

The [reader buffer](../../BtcLean/Impl/ISA/RV64/EvalPayloadBuffer.lean)
is live during both stack allocations and the optional memmove.
The [helper return](../../BtcLean/Impl/ISA/RV64/EvalPayloadInsert.lean)
preserves the mapped interpreter and sized delete. The [release](../../BtcLean/Impl/ISA/RV64/EvalPayloadResume.lean)
protects the two new allocations. Every byte of the reader buffer and
the retired 112-byte helper frame lies outside this protected set.
`Payload.Calls` records all three
operator new calls, the bulk copy when needed, and one sized delete
under the stated contracts. [Verify.returns_payload](#a-single-nonempty-data-push-on-rv64)
connects this result to the verifier. Replay the interpreter with
`lake build BtcLean.Impl.ISA.RV64.EvalPayloadReturn`.

### Returning to the reader after a push on RV64

[Payload.secondReader](../../BtcLean/Impl/ISA/RV64/EvalPayloadSecond.lean)
starts at the same interpreter entry with any nonempty suffix after
the first push. The script object and original bytes must remain
live and separate from the stack header and helper writes. The
[loop continuation](../../BtcLean/Impl/ISA/RV64/EvalCopyNext.lean)
checks the stack depth and advances one opcode position. The byte
cursor advances by the entire token, including the length field.

The [reader vector](../../BtcLean/Impl/ISA/RV64/EvalPayloadData.lean)
and stack element still contain the same data in separate allocations.
The [loop state](../../BtcLean/Impl/ISA/RV64/EvalPayloadFollowing.lean)
has one stack item, no alternate stack items, no open conditionals
and zero counted operations. `Following.refines` reduces the independent
evaluator to execution of the same suffix with one item at position
one. The linked proof stops at the second GetScriptOp entry.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSecond`.
The 14 [nonfinal cases](CoreSpendCheck.lean) check the next reader's
arguments, both payloads, the unread byte and the counters.

[Payload.secondFits](../../BtcLean/Impl/ISA/RV64/EvalPayloadTwo.lean)
continues through the second reader return when the next token's
payload fits the initial allocation. The [reader](../../BtcLean/Impl/ISA/RV64/EvalPayloadReuse.lean)
performs no extra heap call. [The suffix](../../BtcLean/Impl/ISA/RV64/EvalPayloadAgain.lean)
inherits its read permissions from the original script. The
[copied stack item](../../BtcLean/Impl/ISA/RV64/EvalPayloadPreserve.lean)
survives even a full overwrite of the original allocation. The
[return state](../../BtcLean/Impl/ISA/RV64/EvalPayloadReadFits.lean)
includes the saved words, guard, execution counters and caller reads.
On failure the reader publishes opcode 255 and an empty vector.
A successful empty push has the same length and a true return value.
The proof stops at the interpreter's result test before dispatch.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadTwo` and
`lake env lean Verification/ISA/PathAudit.lean`. In
[CoreSpendCheck.lean](CoreSpendCheck.lean) the 14 truncated second
pushes and 17 successful reads check the updated vector, both stack
headers and every byte of the original stack item. The largest case
replaces the reader's entire 520-byte payload.

[Payload.second](../../BtcLean/Impl/ISA/RV64/EvalPayloadBoth.lean)
covers every nonempty suffix after that first legal push. This
includes a second push over the element limit, since the reader
finishes before the interpreter checks the size. The new capacity
is the maximum of the first and second payload lengths. Malformed
tokens have zero payload length.

The [growth path](../../BtcLean/Impl/ISA/RV64/EvalPayloadLarger.lean)
reaches operator new with the second length and sized delete with
the old pointer and capacity. Both calls use the same response
function as the first push. The [protected bytes](../../BtcLean/Impl/ISA/RV64/EvalPayloadLive.lean)
include the reader frame, stack element and its data. The old
reader buffer may change on release. The [stack item](../../BtcLean/Impl/ISA/RV64/EvalPayloadRetained.lean)
and [interpreter frame](../../BtcLean/Impl/ISA/RV64/EvalPayloadGrow.lean)
survive. Both paths stop at the result test at offset 400.

Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadBoth` and
`lake env lean Verification/ISA/PathAudit.lean`. The ten additional
cases in [CoreSpendCheck.lean](CoreSpendCheck.lean) overwrite the
old allocation and caller-saved registers during release. They
include a change from 520 to 521 bytes.

[Payload.secondGrowth](../../BtcLean/Impl/ISA/RV64/EvalPayloadSecondGrowth.lean)
follows two complete pushes from the interpreter entry through the
second insertion. The reader can reuse or grow its allocation. After
the old array is freed, both stack slots point at their own payloads.
The cursor advances by both encoded lengths. Any suffix is still unread.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSecondGrowth`.

[Payload.secondCopy](../../BtcLean/Impl/ISA/RV64/EvalPayloadSecondCopy.lean)
checks dispatch when the second token is also a nonempty push of
at most 520 bytes. The interpreter tests the length of the new
item independently of the allocation capacity. The cursor has
advanced by both token widths and the opcode index is one.
The [full stack call](../../BtcLean/Impl/ISA/RV64/EvalCopyCall.lean)
passes the end of the original element as the insertion position.
Growing the stack inside this call is a separate obligation.
Replay with `lake build BtcLean.Impl.ISA.RV64.EvalPayloadSecondCopy`.

### Testing the top stack item

[X86.Verify.topItem](../../BtcLean/Impl/ISA/X86/VerifyTruth.lean)
starts at offset 523 after the second interpreter returns true on a
nonempty stack. The loop stops at the first nonzero byte or the end.
It checks for negative zero with two SETE instructions and a byte
test. An empty vector goes directly to the false branch. For every
represented item shorter than 2³¹ bytes, the verifier reaches offset
950 for true or 592 for false as determined by `Script.castToBool`.
Restoring the saved locking script pointer leaves memory unchanged.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyTruth`.

[X86.Verify.runPositive](../../BtcLean/Impl/ISA/X86/VerifyPositive.lean)
starts at the second interpreter entry on OP_1 through OP_16. The
returned allocations supply the header and byte read by the verifier.
The checked return and scan reach offset 950. The remaining checks
on the flags, script templates and witness still determine the verdict.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPositive`.

[Verify.topItem](../../BtcLean/Impl/ISA/RV64/VerifyTruth.lean) checks
the linked RV64 stack test after the second EvalScript call. The stack
is nonempty. Its last element can have any represented length below
2³¹. The loop consumes one byte on each zero. The first nonzero byte
selects the true path unless it is a final 0x80. Thus the empty element,
all-zero strings and negative zero all branch to offset 362. True items
branch to offset 646. The proof checks the actual header and byte reads.

[Verify.runPositive](../../BtcLean/Impl/ISA/RV64/VerifyPositive.lean)
starts at the second interpreter entry and reaches offset 646 for
OP_1 through OP_16. The fresh header and payload supply all the
required reads. The verifier proof below supplies the memory and
flag requirements from the initial call. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyPositive`.

[X86.Verify.clearProgram](../../BtcLean/Impl/ISA/X86/VerifyTemplates.lean)
checks the aligned vector store and the witness bit at offset 950.
The path with witness verification off checks the saved P2SH bit.
When witness verification is enabled and the witness predicate
returns false, the same P2SH bit takes the verifier to the shared
call site. Both paths store a false match byte. The call proofs
check the locking script argument and the return addresses at
offsets 1827 and 1491. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyTemplates`.

[X86.Verify.callWitness and callP2SH](../../BtcLean/Impl/ISA/X86/VerifyTemplateCalls.lean)
include the linked helper executions. On a short script, the witness
call returns false to offset 1827 and continues at 1465 when P2SH is
enabled. The P2SH call returns false at 1491 with the match byte
intact. Both calls share the link at stack offset 1864. The saved
P2SH and witness bits at 1896 and 1904 lie above all writes made
during these calls. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyTemplateCalls`.

[X86.Verify.afterP2SH](../../BtcLean/Impl/ISA/X86/VerifyDecision.lean)
starts at the negative P2SH return. With CLEANSTACK off it follows
the saved witness mask to the success path at 1035 or compares the
two witness vector cursors. A nonempty unexpected witness selects
1576. `plain` checks the direct legacy path with no template calls.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyDecision`.

[X86.Verify.chooseShort](../../BtcLean/Impl/ISA/X86/VerifyBranches.lean)
starts at offset 950 with a true item, the saved flags and a short
locking script. It checks all three supported flag combinations with
CLEANSTACK off and witness implying P2SH. The calls, witness comparison
and direct legacy branch all feed the same status decision. The proof
stops before the status write and deallocation. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyBranches`.

[X86.Verify.publish](../../BtcLean/Impl/ISA/X86/VerifyPublish.lean)
follows both status paths. A supplied error pointer receives zero
on success and 42 for an unexpected witness. The verifier skips the
empty program and backup allocations, then reaches offset 750 with
the result in R12 and the main vector bounds in R13 and RBX. Replay
with `lake build BtcLean.Impl.ISA.X86.VerifyPublish`.

[X86.Verify.destroyOne](../../BtcLean/Impl/ISA/X86/VerifyDestroy.lean)
checks the one-element loop at offset 750. A null pointer skips the
payload call. Otherwise the verifier subtracts the buffer pointer
from the capacity pointer and pushes the link at 798. The header
call passes 24 and returns to 836. Both use the linked sized delete
at `0xafdb40` before relocation. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyDestroy`.

[X86.Verify.returns_sequenceOverLimit](../../BtcLean/Impl/ISA/X86/VerifyStackExcessSpend.lean)
checks the failed locking return on x86-64. VerifyScript releases
every occupied item and the array before returning false. The
optional status word lies outside the 120-byte helper area so
the caller can read the stack size error after the releases.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyStackExcessSpend`.

[The x86-64 two-script proof](../../BtcLean/Impl/ISA/X86/VerifySplitSpend.lean)
checks both interpreter calls, the top item, both disabled
template branches and destruction. Each script contributes
one nonempty payload of at most 520 bytes. Given the caller
layout and service contracts, the final return agrees with
`scriptCheck .none` on the selected input and reports status
0 for success or 2 for false.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySplitSpend`.

[The concrete x86-64 caller](../../BtcLean/Impl/ISA/X86/VerifySplitPool.lean)
uses the selected input's `scriptSig` and the matching coin's
`scriptPubKey`. The [pool service](../../BtcLean/Impl/ISA/X86/VerifySplitPoolRuntime.lean)
tracks the first payload through the unlocking return. The locking
call allocates its own reader and grows the one-slot stack to two.
The final return to `0x5000` agrees with `scriptCheck .none` without
an extra layout or runtime hypothesis.

[Both Core callers](../../BtcLean/Impl/ISA/Core/SplitScript.lean)
store the unlocking bytes at `0x2100`. Even with a five-byte push
prefix, the 520-byte payload ends below the locking object at
`0x3000`. The [RV64 caller](../../BtcLean/Impl/ISA/RV64/VerifySplitFixtureScripts.lean)
retains the locking bytes at `0x10000` and the
[resolved copy and release targets](../../BtcLean/Impl/ISA/RV64/VerifySplitFixtureStack.lean).
Replay the caller proofs with
`lake build BtcLean.Impl.ISA.X86.VerifySplitPool BtcLean.Impl.ISA.RV64.VerifySplitFixtureStack`
and check the dependencies with `lake env lean Verification/ISA/PathAudit.lean`.

[X86.Verify.returns_sequence](../../BtcLean/Impl/ISA/X86/VerifySequenceSpend.lean)
checks the empty unlocking script and up to 1,000 nonempty pushes
in the locking script. The last element determines legacy truth.
Both paths release every item, check the guard and return with
the requested status and protected caller reads intact.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySequenceSpend`.

[X86.Verify.MainStack.test](../../BtcLean/Impl/ISA/X86/VerifyStackTest.lean)
reads the final payload at the occupied end of the stack. A false
value takes the direct status 2 path. A true value on the template
miss path gives status 42 for an unexpected witness and 0 otherwise.
The verifier releases every payload and the full array on both paths.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyStackBranches`.

[X86.Verify.finishStack](../../BtcLean/Impl/ISA/X86/VerifyStackFinish.lean)
starts at +750 with a nonempty stack. The 104-byte spill region
stays separate from the array and the remaining payloads. Each
checked release advances by one slot. The last release uses the
full capacity. Replay with `lake build BtcLean.Impl.ISA.X86.VerifyStackFinish`.

[X86.Verify.finishPair](../../BtcLean/Impl/ISA/X86/VerifyPairReturn.lean)
checks the caller's verdict, guard and return after two payload
releases and one array release. The first two calls resume at
offset 798. The final 48-byte release resumes at offset 836.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPairOutcome`.

[X86.Verify.finishOne](../../BtcLean/Impl/ISA/X86/VerifyRelease.lean)
joins these calls to the return. The runtime responds at each reached
delete with the pushed PC, the restored stack height, FS, callee-saved
registers and live bytes. The vector remains live until its own release.
Ownership and separation of the allocations remain caller obligations.
The theorem checks the arguments and assumes successful responses.
The allocator's internal deallocation steps remain outside the proof.
The saved registers, canary and incoming link all survive.
The final Boolean comes from the verifier's R12. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyRelease`.

[X86.Verify.returnDecision](../../BtcLean/Impl/ISA/X86/VerifyOutcome.lean)
checks that the final spills and the optional status store leave
the allocation sizes, saved words and guard intact. The status field
when present must stay live across both releases. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyOutcome`.

[X86.Verify.finishShort](../../BtcLean/Impl/ISA/X86/VerifyShort.lean)
starts at offset 950 with a true item and an empty backup. For short
scripts with CLEANSTACK off and witness implying P2SH, the saved flags
and witness cursors select status zero or 42. The checked path ends
at the caller's return address after the required releases. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyShort`.

[X86.Verify.lockingFixed](../../BtcLean/Impl/ISA/X86/VerifyPositiveData.lean)
tracks the saved P2SH bit, witness pointer, flags, empty copy and caller
saves outside the execution data and main stack header. The positive
return supplies the payload capacity and stack allocation. The fresh
vector avoids the live frame, status and payload. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyPositiveData`.

[X86.Verify.Continuation.finish](../../BtcLean/Impl/ISA/X86/VerifyContinuation.lean)
uses the interpreter's returned stack bounds together with the saved
flags, witness and script pointer. The allocator protects all live
inputs. The delete contracts need only the remaining live bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyContinuation`.

[X86.Verify.fromPositivePk](../../BtcLean/Impl/ISA/X86/VerifyFromPk.lean)
starts at the second EvalScript entry. With the first interpreter's
empty result, saved flags, locking program and witness view in place,
the verifier returns `scriptCheck` for an empty unlocking script and a
single OP_1 through OP_16. Only the two allocation and two release
responses are external. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyFromPk`.

[X86.Verify.reachPk](../../BtcLean/Impl/ISA/X86/VerifyReachPk.lean)
derives the second call from verifier entry for an empty unlocking
script with SIGPUSHONLY off. The witness at stack offset 1952 comes
from the caller or the initialized empty object. The low bit of the
flags at offset 1960 is saved at 1896. Both slots survive the optional
P2SH copy and setup of the second call. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyReachPk`.

[X86.Verify.Locking.program](../../BtcLean/Impl/ISA/X86/VerifyLocking.lean)
checks that the earlier calls preserve the selected script's object
and bytes. The second interpreter starts with its original reader,
version zero, return link and execution data. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyLocking`.

[X86.Verify.Suffix.continuation](../../BtcLean/Impl/ISA/X86/VerifySuffix.lean)
uses the verifier's actual saved flags and witness pointer. The caller
supplies the readable witness cursors when enabled, loaded symbols,
live regions and original return word. The saved registers, canary
copy and backup header come from the checked verifier prefix.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySuffix`.

[X86.Verify.PushInputs.positive](../../BtcLean/Impl/ISA/X86/VerifyNumeric.lean)
transfers the number serializer and first insertion resources from
entry to the locking call. [helpersAfter](../../BtcLean/Impl/ISA/X86/EvalPositive.lean)
checks that the code, guard and two return words still satisfy both
interfaces as execution advances. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyNumeric`.

[X86.Verify.returns_positive](../../BtcLean/Impl/ISA/X86/VerifyPositiveSpend.lean)
begins at the linked x86-64 VerifyScript entry. An empty unlocking
script and one OP_1 through OP_16 give the selected input's
`scriptCheck` verdict. With SIGPUSHONLY and CLEANSTACK off and
witness implying P2SH, a nonempty witness under witness enforcement
returns false and reports error 42. Otherwise the verifier returns
true and reports zero. The status pointer may be null.

The caller supplies mapped code and data, guards, stack and script
representations, a witness view and live memory. The four external
responses implement two successful allocations and their matching
releases at the checked links. The proof restores the six saved
registers, stack and FS and preserves protected reads outside the
verifier and helper frames and optional error slot. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyPositiveSpend` and
`lake env lean Verification/ISA/PathAudit.lean`.

[MemmoveImage](../../BtcLean/Impl/ISA/MemmoveImage.lean) binds
Core's x86-64 `memmove@GLIBC_2.2.5` import. The extractor checks
the undefined symbol, relocation kind, addend and unique entry in
`.rela.plt`. [Memmove.arrives](../../BtcLean/Impl/ISA/X86/Memmove.lean)
decodes the six-byte jump at 0x5a240 and checks the read at 0xfbefe8
with the same load bias. The decoder uses the PC after the instruction.
The slot must already point to the library entry. Lazy binding and
the library body remain outside the trace.

[Memmove.invoke](../../BtcLean/Impl/ISA/X86/MemmoveRuntime.lean)
requires a readable source of two to 520 bytes, a separate writable
destination and a readable return slot. The external response copies
each byte, returns the destination and preserves the live bytes, saved
registers and FS base. Replay with
`lake build BtcLean.Impl.ISA.X86.MemmoveRuntime`.

[X86.StackCopy.request](../../BtcLean/Impl/ISA/X86/StackCopyEntry.lean)
checks the copy helper at `0x7c2260` before relocation. Its caller
supplies a null stack header and insertion position. The helper
saves the source pointer, computes capacity one, pushes the return
address at offset 540 and calls operator new for 24 bytes. Replay
with `lake build BtcLean.Impl.ISA.X86.StackCopyEntry`.

[X86.StackCopy.insert](../../BtcLean/Impl/ISA/X86/StackCopyData.lean)
follows the zero-length branch after allocation. The null source
cursors skip the payload request. With no old elements the helper
reaches the canary check after writing the new header, the main stack
and a private length spill. Replay with
`lake build BtcLean.Impl.ISA.X86.StackCopyData`.

[X86.StackCopy.copyGrowth](../../BtcLean/Impl/ISA/X86/StackCopyGrowCopy.lean)
protects both arrays while allocating the payload. The header
receives the new pointer at the saved insertion offset. The
helper copies one byte itself and uses the resolved memmove for
longer inputs. The earlier elements stay live through the copy.
Replay with `lake build BtcLean.Impl.ISA.X86.StackCopyGrowCopy`.

[X86.StackCopy.returns_growth](../../BtcLean/Impl/ISA/X86/StackCopyGrowthReturn.lean)
checks the linked helper from its entry through RET. Given `n` occupied
slots in a full array, the helper requests `48 * n` bytes, allocates
the payload and uses the inline or bulk copy. It moves all old headers
before calling sized delete with `24 * n`. The release may overwrite
the entire old array. The saved caller and both new allocations survive.
Earlier payloads must stay live outside the output and helper frame.
Replay with `lake build BtcLean.Impl.ISA.X86.StackCopyGrowthReturn`.

[X86.StackCopy.fromRequest](../../BtcLean/Impl/ISA/X86/StackCopyGrowth.lean)
follows the x86-64 helper through both allocations, the payload
copy and the relocation loop. The shared header invariant covers
all earlier items. The trace stops at offset 333 before release.
Replay with `lake build BtcLean.Impl.ISA.X86.StackCopyGrowth`.

[X86.StackCopy.returns_payload](../../BtcLean/Impl/ISA/X86/StackCopyReturn.lean)
checks insertion of a nonempty item into a null stack. The linked
helper requests a 24-byte header and a buffer of the parsed length.
The [two allocation contracts](../../BtcLean/Impl/ISA/X86/StackCopyCalls.lean)
protect old live memory and the new header across the second call.
The one-byte case executes the load and store in the helper. For
two to 520 bytes, the proof checks the import stub and resolved slot
and applies the library contract to those arguments. Both paths set
the end pointer, install the stack, check the guard and return with
the input bytes at the new address. Replay with
`lake build BtcLean.Impl.ISA.X86.StackCopyReturn`.

[X86.StackCopy.returns_first](../../BtcLean/Impl/ISA/X86/StackCopy.lean)
checks the copy helper from entry through RET on a null stack with
an empty source and null insertion position. Its only runtime call
requests one 24-byte allocation. The response supplies fresh storage
and preserves live bytes, saved registers and FS. The helper restores
the caller, leaves the source empty and preserves other live reads
outside its 112-byte frame and the main stack header. Replay with
`lake build BtcLean.Impl.ISA.X86.StackCopy`.

[X86.Eval.Copy.callCopy](../../BtcLean/Impl/ISA/X86/EvalCopyCall.lean)
checks the MINIMALDATA test and linked call after the first read.
The copy helper takes the reader's three null pointers as its source.
[SecondCall.read](../../BtcLean/Impl/ISA/X86/EvalPayloadReadAgain.lean)
keeps the vector end separate from its capacity on every later
read. The full-array helper needs the new data clear of its own
120 bytes of caller storage. [finishAfterLimit](../../BtcLean/Impl/ISA/X86/EvalPayloadFinish.lean)
uses the capacity when releasing the reader at the final exit.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadReadAgain`
and `lake build BtcLean.Impl.ISA.X86.EvalPayloadFinish`.

[X86.Eval.Payload.returns_sequenceOverLimit](../../BtcLean/Impl/ISA/X86/EvalPayloadExcess.lean)
checks the first excess push on x86-64. `firstExcess` also permits
more complete pushes after the error. The interpreter stops at
depth 1,001 and keeps the published headers and payloads intact
when it releases the reader. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalPayloadExcess`.

[X86.Sequence.linkedResponse](../../BtcLean/Impl/ISA/X86/EvalPayloadSequenceAllocator.lean)
checks the two saves below the return link in the x86-64 operator
new wrapper. After a modeled successful malloc, RET uses the original
link and the reader, array and payloads remain live. The caller
still supplies fresh storage. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalPayloadSequenceAllocator`.

[The x86-64 locking push](../../BtcLean/Impl/ISA/X86/EvalSplitReturn.lean)
starts at opcode zero with 1 to 999 inherited slots in a full array.
The checked growth branch moves the headers, copies the new payload
and retires the old array. The interpreter releases the reader at
its actual size before returning both the earlier and new items.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifySplitPrior`.

[X86.Eval.Payload.returns_sequence](../../BtcLean/Impl/ISA/X86/EvalPayloadSequence.lean)
follows every push through the x86-64 interpreter. At exhaustion
the interpreter releases the reader at its capacity and returns
the complete stack. On the spare-slot path,
[SpillRuntime](../../BtcLean/Impl/ISA/X86/EvalPayloadSequenceSpill.lean)
permits the two eight-byte allocator saves below the call link.
The link itself stays protected. The new allocation must still
be separate from all live data, including those stack slots.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadSequence`.

[X86.Sequence.Current.step](../../BtcLean/Impl/ISA/X86/EvalPayloadSequenceStep.lean)
starts at the checkpoint after a depth check. It reads the next
token and inserts the payload by relocating the previous headers
or filling one spare slot. The next checkpoint carries the unread
suffix and the resulting allocation sizes.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadSequenceStep`.

[X86.Eval.Payload.fullPush](../../BtcLean/Impl/ISA/X86/EvalPayloadFull.lean)
checks the call from the reader dispatch through both allocations,
the release of the old array and the return to +2111. It reaches the
same depth test as the spare-capacity path. Both cases append to the
same representation in `Core.StackItems`.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadFullItems`.

[X86.Eval.Payload.sparePush](../../BtcLean/Impl/ISA/X86/EvalPayloadSpare.lean)
follows the branch at +533 to the free slot, the new allocation and
the inline or resolved library copy. The previous headers and reader
remain live when the end pointer advances by 24 bytes. `spareLimit`
reaches +723 within the limit or +8016 on the first excess item.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadSpare`.

[X86.Eval.Payload.returns_pair](../../BtcLean/Impl/ISA/X86/EvalPayloadPairRun.lean)
checks the interpreter from entry to RET for exactly two nonempty
pushes with minimal data policy off. The reader release uses the larger
payload length. Both stack slots and their bytes survive the release.
The top entry holds the second payload, matching `Script.eval`.
The caller still has to test that payload for truth.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadPairRun`.

[X86.Eval.Payload.secondReturned](../../BtcLean/Impl/ISA/X86/EvalPayloadTwoReturn.lean)
checks the path from interpreter entry through the second insertion's
RET. The old array may be overwritten during the release. Both
payloads, the active reader and the unread suffix remain available.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadTwoReturn`.

[X86.Eval.Payload.secondGrowth](../../BtcLean/Impl/ISA/X86/EvalPayloadTwo.lean)
starts EvalScript with two complete nonempty pushes and an
arbitrary suffix. At offset 333 of the second insertion the new
array holds both payloads in order. The old array remains installed
until the helper releases it and publishes the new cursors.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadTwo`.

[X86.Eval.Payload.secondInsertion](../../BtcLean/Impl/ISA/X86/EvalPayloadAppend.lean)
follows two complete pushes of one to 520 bytes and any trailing
suffix. At the second stack call the insertion position is the old
end pointer. The reader capacity is the larger of the two lengths.
The frame keeps the caller and both payloads intact.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadAppend`.

[X86.Eval.Payload.AtAppend.request](../../BtcLean/Impl/ISA/X86/EvalPayloadReserve.lean)
checks the linked allocation request at the second insertion.
The general helper counts the old 24-byte headers and requests
room for twice as many for depths from one to 1,000. The trace
stops at operator new with the original caller and both payloads.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadReserve`.

[X86.Eval.Payload.second](../../BtcLean/Impl/ISA/X86/EvalPayloadBoth.lean)
uses the remaining bytes after the first push. The second reader
returns at offset 533 with the exact token result, including a
parse failure. Only a larger payload requires a replacement buffer
and a sized release of the old one. The first stack element and
its bytes survive both paths. Position remains one and the operation
count remains zero. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalPayloadBoth`.

[X86.Eval.Payload.secondReader](../../BtcLean/Impl/ISA/X86/EvalPayloadSecond.lean)
checks the nonterminal path after a first data push. The interpreter
checks depth, advances the opcode position to one and reloads the
end of the script before calling GetScriptOp again. The caller must
preserve the original script object. The stack item and reader
vector still hold separate copies of the first payload at this call.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadSecond`.

[X86.Eval.Payload.finishBounded](../../BtcLean/Impl/ISA/X86/EvalPayloadFinish.lean)
checks the path from the last copy return through the interpreter RET.
The main stack depth comes from the distance between its iterators.
For at most 1,000 items, an empty alternate stack, balanced conditionals
and a final cursor, cleanup releases the reader at capacity. A caller
can protect the entire stack during the release. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalPayloadFinish`.

[X86.Eval.Payload.returns_single](../../BtcLean/Impl/ISA/X86/EvalPayloadReturn.lean)
connects the insertion to the checked EvalScript return when the
push consumes the script. The proof keeps the parsed buffer live
across two more allocations and proves that deleting this buffer
leaves the stack and its contents intact. The reader and both stack
allocations have separate contracts, as do the resolved copy and
release. A successful interpreter return can still leave a false
item. The final truth test belongs to VerifyScript.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadReturn`.

For a first push of one to 520 bytes,
[X86.Eval.Payload.ready](../../BtcLean/Impl/ISA/X86/EvalPayloadReady.lean)
checks the call from EvalScript to the stack insertion helper.
The reader allocates a buffer and copies the payload from the script.
The proof follows the first dispatch and checks the helper entry,
including the source vector, null stack, caller frame and return
address. It allows a remaining suffix. The insertion and subsequent
evaluation are separate obligations.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalPayloadReady`.

[X86.Eval.Copy.insert](../../BtcLean/Impl/ISA/X86/EvalCopy.lean)
checks the return to offset 2111 with a single empty element. The
helper and its return address occupy 120 bytes of the 136 bytes
reserved below EvalScript. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalCopy`.

[X86.Eval.Copy.returns_zero](../../BtcLean/Impl/ISA/X86/EvalCopyReturn.lean)
checks EvalScript from entry through RET for an empty main stack
and OP_0 with MINIMALDATA off. The copy branch counts one item and
rejoins the combined limit check at offset 684. Both paths use
[returns_balanced](../../BtcLean/Impl/ISA/X86/EvalSuccess.lean)
from offset 723. The caller sees success with one empty item, as
in `Script.eval`. The only external request allocates 24 bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalCopyReturn` and
`lake env lean Verification/ISA/PathAudit.lean`.

[X86.Verify.finishZero](../../BtcLean/Impl/ISA/X86/VerifyZero.lean)
follows the Boolean test of the empty item. With no backup allocation
the verifier stores status two if requested and jumps to cleanup at
offset 750. It skips payload deletion, releases the 24-byte element
and returns false. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyZero`.

[X86.Verify.pairTest](../../BtcLean/Impl/ISA/X86/VerifyPairChoice.lean)
starts at the verifier entry and follows both interpreter calls to the
truth test. The first bulk copy uses `PushLibrary`. The runtime provides
the second copy binding and live spans at the reached append.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPairChoice`.

[X86.Verify.returns_pair](../../BtcLean/Impl/ISA/X86/VerifyPairSpend.lean)
checks the precedence of a false second payload over an unexpected
witness. `PairRuntime` supplies the responses for the interpreter call
and the three releases that follow the decision.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPairSpend`.

[X86.Verify.returns_payload](../../BtcLean/Impl/ISA/X86/VerifyPushSpend.lean)
checks the final truth scan on the item produced by EvalScript.
False items reach the error path before the witness check. True
items reach the P2SH and witness tests when enabled. A complete
data push cannot be either template, even at a length of 23 bytes.
The proof uses the selected input's witness emptiness and follows
both stack deallocations through the caller return.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyPushSpend`.

[X86.Verify.returns_zero](../../BtcLean/Impl/ISA/X86/VerifyZeroSpend.lean)
starts at VerifyScript for an empty scriptSig and a scriptPubKey
containing just OP_0. SIGPUSHONLY and MINIMALDATA are off. The
verifier rejects before inspecting the witness. Both interpreter
calls use their linked return addresses. The two runtime responses
are the successful 24-byte allocation and its matching sized delete.
RAX returns zero, which agrees with `scriptCheck` on the selected
input. The caller recovers the six callee-saved registers, FS and
RSP. Protected reads retain their original values.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyZeroSpend` and
`lake env lean Verification/ISA/PathAudit.lean`.

The [x86-64 OP_DUP dispatch](../../BtcLean/Impl/ISA/X86/EvalDupDispatch.lean)
starts at EvalScript offset 533 after a successful read. The active
base-script path charges one operation when the old count is below
201 and reads the signed displacement at byte 156 of the linked
table. The [handler](../../BtcLean/Impl/ISA/X86/EvalDupRequest.lean)
starts at offset 6656 with one nonempty stack item of at most 520
bytes. It computes the byte count from the two source cursors,
clears the temporary vector and pushes the return address at
offset 6749. The proof ends at operator new entry.
The path audit checks that OP_NOP and OP_DUP use the shared count
and table proofs and that the lookup reads the pinned entry.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalDupRequest` and
`lake env lean Verification/ISA/PathAudit.lean`.

[Dup.enter](../../BtcLean/Impl/ISA/X86/EvalDupEntry.lean) starts
at the linked x86-64 interpreter for the one-byte script `0x76`. GetScriptOp leaves a null data vector and advances the cursor
to the end. Dispatch reaches OP_DUP with one operation charged.
After allocation, the [setup](../../BtcLean/Impl/ISA/X86/EvalDupPrepare.lean)
sets the temporary cursors and limit at RSP + 736.
The [copy branches](../../BtcLean/Impl/ISA/X86/EvalDupTransfer.lean)
write a single byte inline or pass the source, destination and length
to memmove. Separate proofs check the reload at its return site and
the [growth call](../../BtcLean/Impl/ISA/X86/EvalDupGrowCall.lean)
with a full one-item stack. The [release](../../BtcLean/Impl/ISA/X86/EvalDupRelease.lean)
reloads the temporary and its allocation size. The sized delete
returns to offset 6909, which jumps to the depth test at 638.
These local checks start from the stated call and return states.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalDupEntry BtcLean.Impl.ISA.X86.EvalDupRelease`.

[Dup.handlerToDepth](../../BtcLean/Impl/ISA/X86/EvalDupHandler.lean)
links those steps from handler entry at 6656 through the combined
depth check. It assumes a full one-item array, a live nonempty
payload of at most 520 bytes and the specified external responses.
The [first allocation](../../BtcLean/Impl/ISA/X86/EvalDupAllocate.lean)
allows two spill words below the link, outside the inherited data.
The [growth helper](../../BtcLean/Impl/ISA/X86/EvalDupGrowth.lean)
returns at 6875 with a 48-byte array and a second copy. After
[deleting the temporary](../../BtcLean/Impl/ISA/X86/EvalDupDelete.lean)
both items still hold the original bytes. The linked depth check
continues to 723. Replay with
`lake build BtcLean.Impl.ISA.X86.EvalDupHandler`.

[Eval.Dup.returns_dup](../../BtcLean/Impl/ISA/X86/EvalDupReturn.lean)
connects the entry and handler to the interpreter RET.
[Verify.returns_dup](../../BtcLean/Impl/ISA/X86/VerifyDupSpend.lean)
checks both interpreter returns, the top scan, cleanup and outer RET.
The selected scriptSig pushes one nonempty payload of 1 to 520 bytes,
the spent scriptPubKey is `0x76` and the flags are clear.
[The concrete caller](../../BtcLean/Impl/ISA/X86/VerifyDupPool.lean)
loads both scripts, the pinned code and the dispatch table. Its
deterministic operator new response at the 6749 link reuses the
reader's size class only after the unlocking interpreter has released
that buffer. The new temporary misses the inherited slot and data.
The checked growth call allocates the second payload separately.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyDupPool`.

[Verify.reachUnlockSequence](../../BtcLean/Impl/ISA/X86/VerifyUnlockLock.lean)
starts with a nonempty scriptSig of up to 1,000 complete nonempty
data pushes and at most 10,000 encoded bytes. With flags clear and
[the stated caller and service resources](../../BtcLean/Impl/ISA/X86/VerifyUnlockEntry.lean),
the first EvalScript returns at +324. The call with return link +523
passes the occupied array, its full capacity and all the payloads.
Reading those payloads top first agrees with scriptSig evaluation.
[Verify.reachDupPrefix](../../BtcLean/Impl/ISA/X86/VerifyUnlockPrefix.lean)
checks the first locking read and dispatch to EvalScript+6656,
with one operation charged and all following bytes intact.
[Verify.reachKeyHashDup](../../BtcLean/Impl/ISA/X86/VerifyUnlockKeyHash.lean)
specializes to two pushes and the standard 25-byte P2PKH output.
The signature bytes occupy slot zero and the public key bytes
occupy slot one. This proves the stack at OP_DUP entry. Neither
payload has been validated and the hash comparison has yet to run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockKeyHash`.

[SequencePool.KeyHash.reach](../../BtcLean/Impl/ISA/X86/VerifyUnlockPoolKeyHash.lean)
supplies the concrete initial memory and runtime for this prefix.
The scriptSig data starts at `0x2100`. Even two maximal payloads
with four-byte length fields end before the locking object at
`0x3000`. The responder uses the same resolved memory copy and
allocation rules for both interpreter execution records. The first
locking read advances from `0x10000` to `0x10001`, leaving 24 bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPoolKeyHash`.

[DupPrefix.copyKey](../../BtcLean/Impl/ISA/X86/VerifyUnlockCopy.lean)
derives the capacity of two from the scriptSig insertion history.
The [linked handler](../../BtcLean/Impl/ISA/X86/EvalDupFull.lean)
addresses the last header at offset 24 in the aligned allocation.
It copies the key into a temporary, calls the checked growth helper,
then releases the temporary and passes the depth check. At +723 the
96-byte array has three occupied slots with separate payload
allocations. The original signature and key remain in order, the
new copy holds the same key, and the unread locking bytes survive.
This continuation requires explicit responses at the reached
runtime calls. It stops before the position increment and the
next opcode read.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCopy`.

[SequencePool.KeyHash.duplicate](../../BtcLean/Impl/ISA/X86/VerifyUnlockPoolCopy.lean)
supplies the handler responses from the two parsed unlocking pushes
and the spent P2PKH bytes. The unlocking history fixes the allocator
counter at two. After the unlocking interpreter releases its reader,
the temporary can reuse that space. The third payload has its own
allocation. The checked result exposes all three slots and proves
the two key ranges disjoint. It ends at the same +723 continuation.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPoolCopy`.

[SequencePool.KeyHash.enterHash](../../BtcLean/Impl/ISA/X86/VerifyUnlockPoolHash.lean)
continues the same caller through the position increment, the next
linked GetScriptOp call and the charge for OP_HASH160. Entry 90 of
the mapped dispatch table selects EvalScript+2564. Register 6
retains opcode 169 for the shared handler. The signature
and two independently allocated copies of the key survive, along
with the remaining 23 bytes starting at the digest push. The result
tracks the position increment relative to its prior value and the
absolute operation count of two. It stops before hashing the key.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPoolHash`.

[SequencePool.KeyHash.acquire](../../BtcLean/Impl/ISA/X86/VerifyUnlockDigest.lean)
follows the linked branch through +8134 and back to +2645. The
interpreter clears the vector at RSP+960 and calls operator new for
20 bytes. The deterministic service recognizes the pushed +2675
link and reuses the 20-byte reader size class after the unlocking
reader and OP_DUP temporary have both been released. The new
allocation is disjoint from the four-slot array, all three live
payloads and the protected caller. At +2675 R13 still addresses
the copied key header. The digest buffer has no contents guarantee
at this point. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyUnlockDigest`.

[SequencePool.KeyHash.beginSha](../../BtcLean/Impl/ISA/X86/VerifyUnlockSha.lean)
checks all four overlapping stores within the 20-byte allocation.
The handler publishes the vector's end and capacity and tests
the saved opcode. At EvalScript+9537 R13 selects the third slot,
whose copied key occupies a readable range separate from both
the result and the caller frame. RDI points at 104 writable bytes
in that frame. This proof ends before clearing the SHA context.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSha`.

[SequencePool.KeyHash.callSha](../../BtcLean/Impl/ISA/X86/VerifyUnlockShaConstructor.lean)
follows the same two unlocking pushes through `REP STOSQ` and the
linked SHA-256 constructor call. The direction flag is clear on
the allocator's actual return. The handler zeros 104 bytes and
pushes the return link to EvalScript+9555. R13 still selects the
copied public key in a separate readable allocation. All
three stack entries, the result vector and the rest of the script
survive. This proof stops at the first constructor instruction.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockShaConstructor`.

[SequencePool.KeyHash.writeSha](../../BtcLean/Impl/ISA/X86/VerifyUnlockShaWriter.lean)
checks both aligned loads of the pinned SHA-256 initial vector.
The eight words agree with `Sha256.initialHash`. The constructor
zeros the count, checks the saved guard and returns to
EvalScript+9555. The next call reaches Write with the initialized
receiver in RDI and the copied public key's address and length in
RSI and RDX. Its readable range is separate from the receiver,
result buffer and return link to EvalScript+9574. The three
stack items and 23 unread locking bytes survive at entry to Write.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockShaWriter`.

[Writing.initial](../../BtcLean/Impl/ISA/X86/VerifyUnlockShaInitial.lean)
splits each packed pair at the actual Write entry. Reading eight
32-bit words and the byte count from RDI now yields the common
`Core.Sha.Initial` predicate.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockShaInitial`.

[SequencePool.KeyHash.callRipemd](../../BtcLean/Impl/ISA/X86/VerifyUnlockShaThrough.lean)
checks the caller between the two [Core SHA-256 services](../../BtcLean/Impl/ISA/Core/ShaWrite.lean).
The modeled replies at Write and Finalize allow independent contents
in 4 KiB of private stack below each saved link. The caller resumes at
EvalScript+9574, checks the 20-byte result size and supplies a separate
32-byte destination. Finalize returns at EvalScript+9616. The checked
call to the RIPEMD-160 constructor pushes EvalScript+9631. At entry,
R14 selects SHA-256 of the copied public key. Both original items,
the copy, the unread script and the zeroed 20-byte vector survive.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockShaThrough`.

[SequencePool.KeyHash.hashReturned](../../BtcLean/Impl/ISA/X86/VerifyUnlockHashReturned.lean)
checks the linked RIPEMD-160 constructor through its RET to
EvalScript+9631. A vector load supplies four initial words and a
scalar immediate supplies the fifth. The interpreter passes all
32 bytes of the SHA-256 output to [Write](../../BtcLean/Impl/ISA/Core/RipemdWrite.lean).
Its return value in RAX selects the receiver for
[Finalize](../../BtcLean/Impl/ISA/Core/RipemdFinalize.lean).
Each modeled method can leave independent contents in 4 KiB of
stack below the saved link. At EvalScript+9658 the local vector at
`RSP + 960` holds exactly `HASH160(key)`. The caller still owns the
signature, key and copied key at this point.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockHashReturned`.

[SequencePool.KeyHash.afterDrop](../../BtcLean/Impl/ISA/X86/VerifyUnlockHashRemoved.lean)
follows the jump back to EvalScript+2843. The interpreter shortens
the occupied prefix from three slots to two and passes the pointer
and capacity from slot three to sized delete. The pool response
resumes at EvalScript+2899. The caller retains the signature, original
key, separate digest, two operation charges and 23 unread bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockHashRemoved`.

[SequencePool.KeyHash.copyResult](../../BtcLean/Impl/ISA/X86/VerifyUnlockHashCopied.lean)
checks the 20-byte request from the digest vector and the response
at EvalScript+2969. The pool reuses the third payload slot. Even
when the retired key occupied one byte, all 20 new bytes are
separate from the signature, key, array and temporary result.
The checked memmove stub uses the resolved loader slot. At
EvalScript+3032 its response has copied HASH160 to the new
destination. The caller has yet to advance the occupied end.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockHashCopied`.

[SequencePool.KeyHash.stackHash](../../BtcLean/Impl/ISA/X86/VerifyUnlockHashComplete.lean)
follows the stores to the new payload's end and the stack's
occupied end. The interpreter preserves its saved registers,
reader, guard and two opcode charges. Sized delete takes the
separate 20-byte temporary and resumes at EvalScript+3093.
The linked depth test checks three items and an empty alternate
stack. At EvalScript+723 the remaining 23 bytes still encode the
expected hash push, EQUALVERIFY and CHECKSIG.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete`.

[SequencePool.KeyHash.readCommitment](../../BtcLean/Impl/ISA/X86/VerifyUnlockReadCommitment.lean)
checks the loop transition and direct push of the selected 20-byte
commitment up to the GetScriptOp return at EvalScript +533. The linked
reader allocates a new vector at the address of the released temporary.
Its exact bytes come from the locking script. The stack still owns three
items and the next byte is OP_EQUALVERIFY. No comparison has run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockReadCommitment`.

[SequencePool.KeyHash.pushCommitment](../../BtcLean/Impl/ISA/X86/VerifyUnlockPushCommitment.lean)
checks the in-place insertion of the commitment after the hash calls.
The modeled allocator and memmove replies preserve the first three
items and the reader. The comparison operands occupy separate 20-byte
buffers. EvalScript reaches +723 with OP_EQUALVERIFY and OP_CHECKSIG
unread. Equality of the two operands is still open.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPushCommitment`.

[SequencePool.KeyHash.reachEqualVerify](../../BtcLean/Impl/ISA/X86/VerifyUnlockEqualEntry.lean)
checks the one-byte OP_EQUALVERIFY read into a reusable vector and
the signed jump via table entry 57. The linked BT and SETB admit
opcode 136. At +3342 the stack still owns both 20-byte operands,
the operation count is three and the cursor points at OP_CHECKSIG.
The comparison runs after this boundary.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockEqualEntry`.

[SequencePool.KeyHash.reachCompare](../../BtcLean/Impl/ISA/X86/VerifyUnlockCompare.lean)
checks the x86-64 Core caller and its mapped `memcmp@plt` jump. The
resolved slot selects `0x5400` and the return link is EvalScript +18118.
RDI points at the digest of the selected key, RSI at the locking commitment
and RDX holds 20. Both ranges lie outside the link and 4 KiB scratch area.
The `Core.Memcmp` relation has at least one reply and determines the EAX
zero test for every reply. This stops at the service entry.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCompare`.

[SequencePool.KeyHash.compareCommitment](../../BtcLean/Impl/ISA/X86/VerifyUnlockCompared.lean)
binds the resolved service to a C comparison on the actual arguments.
The previous copy response clears DF. The existing decoder produces only
in-range destinations, so every checked step preserves that flag. All
allowed RAX values, caller-saved registers and 4 KiB scratch contents
return to EvalScript +18118. The linked test and SETE use just EAX to
record equality in R13B and reach +17771. The four live items and the
last script byte are preserved. Both operand releases still follow.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCompared`.

[Both operand releases](../../BtcLean/Impl/ISA/X86/VerifyUnlockAfterOperands.lean)
use the actual 20-byte allocations in stack order and the modeled
sized-delete responder. At EvalScript +17868 two of the four slots
remain occupied. Every permitted memcmp response retains its equality
byte in R13B. The reader still owns its 20-byte allocation and the
caller has yet to select a Boolean vector.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands`.

[The Boolean selector](../../BtcLean/Impl/ISA/X86/VerifyUnlockBoolean.lean)
uses the low comparison byte to choose the correct linked global and
reaches +17910 with a free third slot. The P2PKH fixture models
post-initialization memory. It stores the true header at 0xfcfe90
with byte 1 at 0x1000000 and the empty false header at 0xfcfeb0.
The proof reads them back and checks that the linked popstack body
is mapped. Global initialization and execution of that helper are
outside this claim.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockBoolean`.

[Saved registers at the selector](../../BtcLean/Impl/ISA/X86/VerifyUnlockCallerSelect.lean)
ties the interpreter's six saves to the locking call at VerifyScript +523.
The verifier's own saved registers, canary and empty backup also survive.
This holds at +17910 for all four hash scratch choices and all allowed
comparison responses. It covers the save areas before cleanup.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCallerSelect`.

[The Boolean allocation](../../BtcLean/Impl/ISA/X86/VerifyUnlockBooleanAllocated.lean)
reads the selected length and clears the free third slot. A match
reaches operator new with size one and link +17952. The responder
returns the retired digest address, now separate from the live array,
reader and both unlocking items. A mismatch takes the empty branch
without allocating. Both routes reach +17955 before writing the new
vector, with OP_CHECKSIG still unread.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockBooleanAllocated`.

[The checked result copy](../../BtcLean/Impl/ISA/X86/VerifyUnlockBooleanResult.lean)
uses the linked short branch on both encodings. A match copies
one byte from the initialized true vector. A mismatch leaves
the empty vector with no payload read or write. Both paths
advance the main stack end to three occupied slots, check opcode
136 and arrive at +18043 with the same comparison bit and the
unread CHECKSIG byte. The next instruction tests that bit.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockBooleanResult`.

[The EQUALVERIFY branch](../../BtcLean/Impl/ISA/X86/VerifyUnlockBooleanExit.lean)
tests R13B. A match jumps to the popstack caller at +12710.
A mismatch reports error 11, releases the 20-byte reader and checks
the canary and return link. EvalScript returns false to VerifyScript
+523. The verifier still has to destroy the main stack.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockBooleanExit`.

[The x86-64 rejection proof](../../BtcLean/Impl/ISA/X86/VerifyUnlockReject.lean)
continues from VerifyScript +523. It releases the signature and key,
skips the empty third vector and frees the four-slot allocation. Every
admitted hash scratch and comparison response leads to a checked return
with false and error 11. The same two nonempty pushes and spent P2PKH
script yield false in scriptCheck with flags clear. No signature check
runs on this mismatch path.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockReject`.

[The x86-64 matching path](../../BtcLean/Impl/ISA/X86/VerifyUnlockPopMatch.lean)
loads the main object and runs the pinned popstack helper. It checks
the guard, passes the matching one-byte allocation to sized delete
and resumes the interpreter at +12725. The two original payloads and
the reader survive the depth check at +723. OP_CHECKSIG remains unread.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPopMatch`.

[The x86-64 OP_CHECKSIG entry](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckSig.lean)
executes the position update and final GetScriptOp call using the empty
reader with capacity 20. Table entry 93 selects +3420, with four charged
opcodes and the cursor at script end. Both original vectors are intact.
The proof stops before invoking the signature checker.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckSig`.

[X86.Verify.SequencePool.KeyHash.reachSigCall](../../BtcLean/Impl/ISA/X86/VerifyUnlockSignature.lean)
follows the two-item stack through CHECKSIG to the mapped EvalChecksig
entry. The four words above the link back to +13704 carry the checker,
base version, error pointer and Boolean result address. The checked caller
initializes the result byte to one. The flags, script start, execution data
and checker arguments refer to observed interpreter fields. This boundary
does not bind a transaction checker object or claim a signature verdict.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSignature`.

[X86.Verify.SequencePool.KeyHash.reachBoundSigCall](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigReach.lean)
recovers the four saved CHECKSIG arguments from the same checked path.
RDX and RCX select the full 25 bytes at 0x10000. R8 points at the
execution record and R9 carries zero flags. The first stack argument
is 0x4800. `existsBoundSigCall` chooses permitted replies for an actual
entry. The fixture supplies no checker object at that address and the
proof stops before signature validation.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigReach`.

[X86.Verify.SequencePool.KeyHash.reachSignatureBuilder](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigBuilder.lean)
checks the six register saves, base-version branch and 25 iterations of the
inline script copy under the same hash and comparison replies. It reaches
`CScript::operator<<` at `0x5356d0` with `EvalChecksig +539` on the stack.
Both input vectors remain readable. The result stops at builder entry and
assumes no implementation for the checker at `0x4800`.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigBuilder`.

[X86.Verify.SequencePool.KeyHash.reachSignatureInsert](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigFirst.lean)
checks the builder's comparisons with 75, 255 and 65535. The three
reachable calls pass the first signature push byte to the local copy of
`prevector::insert` at `0x517d80` with link +90, +317 or +429. The
fixture maps the growth helper and both C allocation stubs, with
`malloc` and `free` resolved to `0x5500` and `0x5600`. The trace stops
at the first insertion, before either allocation or signature checking.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigFirst`.

The [x86-64 signature marker](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigMarker.lean)
proof follows the first inline append through the linked memmove
stub. The insertion point equals the old end, so the existing
copy responder receives a zero count and preserves every byte.
The checked helper increments the direct count, stores the selected
marker and checks the guard before returning to +90, +317 or +429.
The remaining header bytes, payload and signature check are still
ahead of this point.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigMarker`.

The [x86-64 signature header](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigHeader.lean)
proof reaches the builder's common +90 payload setup. A direct push
through 75 bytes needs only the marker. Lengths 76 through 255 make a
second checked insertion, then return to +363. At 256 through 520 bytes
the builder uses an empty shift and a little-endian word store at +681.
Both shifts follow the linked stub to the existing copy service. The
proof keeps the two input vectors, the locking bytes and the exact
inline count. The signature payload and signature check remain open.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigHeader`.

The [x86-64 capacity branch](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigSize.lean)
reloads the source bounds and the completed header size. The linked
comparison selects +133 for at most 27 signature bytes and +480
otherwise. The direct call saves +150 before the empty shift. The
growth call saves +494 and requests 43 to 784 bytes of capacity.
The proof ends at the selected callee, before the payload copy.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigSize`.

The [x86-64 payload proof](../../BtcLean/Impl/ISA/X86/EvalSignatureFill.lean)
starts at +150 with a readable signature, a canonical header and
a separate writable payload range. The count update and byte loop
reach +194. The proof joins every copied byte to the existing header
to recover `Script.pushEncoding`. The [eight regression vectors](../../BtcLean/Impl/ISA/X86/EvalSignatureLoop.lean)
cover 1, 27, 28, 75, 76, 255, 256 and 520 bytes, retaining a final
hash-type byte in each case. A separate checked epilogue restores
six saved registers and returns to EvalChecksig +539 when the
builder frame is intact. These lemmas leave the connection from
the preceding capacity and shift calls to +150 open.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigExit`.

The [x86-64 inline caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigInlineReach.lean)
connects the matching key-hash spend to this loop and return for
signatures of 1 through 27 bytes. The linked stub and resolved
`memmove` response move a suffix of length zero. The actual
count update, byte loop and checked return reach EvalChecksig +539
with the encoded signature in the inline object and both original
input vectors intact. At 27 bytes the header and signature occupy
all 28 inline bytes. The theorem covers all earlier admitted responses
and exhibits an execution. The checker has yet to run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigInlineReach`.

For [longer x86-64 signatures](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigAllocated.lean),
the old inline count selects the first allocation path. The helper
calls malloc through its mapped stub with the canonical push length
plus half that length rounded down. The explicit one-call service
recognizes the resolved target, +128 link and 43 to 784-byte request
range. It returns `0x4600000` with the memory unchanged. The proof
establishes a fresh aligned region of the requested size, separate
from the caller, original signature and key, all four stack slots,
reader and bookkeeping word. This result ends before copying the
header into that region.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigAllocated`.

The [x86-64 transfer proof](../../BtcLean/Impl/ISA/X86/EvalSignatureRelocate.lean)
starts with a nonzero allocation result and disjoint, accessible
header ranges. A one-byte header goes directly to publication.
For a two-byte header the final word overwrites byte zero with the
same value. For a three-byte header it supplies bytes one and two.
Separate checked blocks publish the pointer, capacity and old count
plus 29, then check the guard and return through the saved link
when the frame is intact.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalSignatureResized`.

For a matching key and a signature of 28 to 520 bytes, the
[x86-64 growth return](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigGrew.lean)
uses the reached malloc request, the successful response and the
same transferred header. Its checked RET reaches the builder at +494
with both copies of the header width, the original source vector
bounds and the fresh allocation's pointer and measured capacity.
The payload copy follows this point.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigGrew`.

The [x86-64 signature push](../../BtcLean/Impl/ISA/X86/VerifyUnlockSigPushReach.lean)
starts with the two unlocking pushes and a matching key hash.
The checked instructions read the biased count after growth and
move the empty suffix from the current end to the future end.
The same linked copy service handles both representations. The
payload loop and RET leave the helper at +539 with the signature,
including its hash type, encoded by `Script.pushEncoding`. This holds
for every admitted earlier response, and `existsSignaturePush`
exhibits a path. The caller still has to run `FindAndDelete` and
check the signature.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSigPushReach`.

The [x86-64 deletion entry](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindReach.lean)
starts from the same matching key hash and two unlocking pushes.
The signature helper pushes +552 and passes the copied program
and the encoded signature to `FindAndDelete`. At +49 the routine
has compared the stored pattern count with 28, with both byte
ranges intact. The two representations follow from the observed
first bytes and storage bounds. The proof stops before the scan.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindReach`.

The [CMOVA checks](../../BtcLean/Impl/ISA/X86/Cmova32.lean) cover the
actual count selection in the deletion routine. The 32-bit form
requires two unprefixed register operands and rejects missing bytes.
The checks cover the boundary counts 27, 28 and 29, both outcomes,
and the unchanged destination of the false 64-bit form.
Replay with `lake build BtcLean.Impl.ISA.X86.Cmova32`.

The [RIP-relative vector loads](../../BtcLean/Impl/ISA/X86/MovdquRip.lean)
at +2148 and +2156 of the x86-64 SignatureHash read consecutive halves
of the linked integer one. Both use the end of the decoded instruction
as the base for a signed displacement. The checker requires all sixteen
bytes of each read. The existing aligned opcode keeps its alignment test.
The same ordered loader installs the data constant above the stack.
Replay with `lake build BtcLean.Impl.ISA.X86.MovdquRip`.

The [stack load](../../BtcLean/Impl/ISA/X86/MovdqaStack.lean)
at +1030 in `FindAndDelete` reads XMM1 at RSP + 80. The added
MOVDQA form uses a stack base with no index. All sixteen bytes must
be readable and the address must be 16-byte aligned. This checks
the load itself. A deletion path still needs to establish the
source contents and access conditions.
Replay with `lake build BtcLean.Impl.ISA.X86.MovdqaStack`.

At [the first copy iteration](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindScan.lean)
the 25-byte locking program is inline. The same checked call handles
both storage forms of the signature push and passes the nonempty
pattern test. The local result is empty, the input cursor starts at
the first opcode and the original caller saves remain live.
The loop itself has yet to compare or remove any bytes.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindScan`.

The [variable shift](../../BtcLean/Impl/ISA/X86/ShiftCl.lean)
decodes the linked `SHLQ CL, DI` and `SETE AL` in the Go comparison.
The decoder accepts only register operands with `48 D3 /4`.
A zero masked count preserves every register and flag. Otherwise
the model tracks the zero flag for the following equality test.
Replay with `lake build BtcLean.Impl.ISA.X86.ShiftCl`.

The [separator comparison](../../BtcLean/Impl/ISA/X86/CmpSeparator.lean)
at +224 in the x86-64 removeOpcodeRaw helper compares R8B with the
opcode byte at RDX. Only the exact encoding `44 38 02` extends the
unprefixed comparisons. A readable byte suffices, and the zero
flag records equality independently of the other register bits.
Replay with `lake build BtcLean.Impl.ISA.X86.CmpSeparator`.

The [byte comparison](../../BtcLean/Impl/ISA/X86/CmpByteReg.lean)
in the x86-64 deletion loop reads only the current pattern byte
and compares it with the low byte of RCX. The new 38 /r form
takes an unprefixed memory operand and AL, CL, DL or BL. Flags
agree with the existing immediate comparison for every register
value. These checks cover the instruction, including its memory
permission, independently of how often the loop visits it.
Replay with `lake build BtcLean.Impl.ISA.X86.CmpByteReg`.

The [retained-fragment loop](../../BtcLean/Impl/ISA/X86/EvalDeletionCopy.lean)
in x86-64 `FindAndDelete` copies the bytes between the saved input
pointer and the advanced cursor. Its checked blocks derive the
+209 link and zero-count memmove arguments. The caller must supply
the reached return from the copy service. The following blocks
check the two size stores and copy exactly the intervening bytes.
Only the nonempty path refreshes the size spill before +265. That
store preserves memory because both counts already agree.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalDeletionRefresh`.

The [deletion caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindFirst.lean)
now follows the actual import slot and zero-count copy response.
The loop appends an in-bounds fragment directly from the 25-byte
program. On the first iteration both pointers address OP_DUP,
so the result and the deletion count remain zero. Both earlier
response quantifiers and the concrete execution witness reach
+265 before the first pattern test.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindFirst`.

The [pattern comparison](../../BtcLean/Impl/ISA/X86/EvalDeletionCompared.lean)
checks the byte loop at +369 against equality of two nonempty ranges.
The length branches use the direct size or remove the allocation bias.
An allocated pattern cannot fit in the original 25 bytes. With a
21-byte match and two remaining bytes, the checked +528 branch saves
the new cursor and counts one deletion before returning to +377.
These local proofs stop before the next token read.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalDeletionConsume`.

The [cursor decision](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindDecision.lean)
uses both actual objects and the saved program cursor. Whenever
the encoding fits, the checked byte loop tests the corresponding
interval. The direct length byte and all signature bytes must match.
The exceptional case skips the hash push, sets the count to one,
and retries the length test with two bytes remaining. All outcomes
arrive at +377 with the retained bytes intact before GetScriptOp.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindDecision`.

The [deletion reader](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindInvoke.lean)
uses GetOp.checked_getScriptOp with the original inline locking
bytes and no payload vector. The child frame and link occupy 96
bytes below the parent. Its two output fields occupy the 12 bytes
immediately before the retained result. A successful read returns
to +149 with the full token interval. The empty suffix reaches
+895 with the deletion count unchanged.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindAgain`.

The [exhausted scan](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindScanned.lean)
includes both the earlier response quantifiers and a concrete
response witness. Each iteration composes the checked comparison,
reader and copy with the resolved empty shift. The temporary
contains 25 bytes and zero removals for a different signature,
or four bytes and one removal for an equal signature. These
claims stop at +895 before publication and the caller return.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindScanned`.

The [count branch](../../BtcLean/Impl/ISA/X86/EvalDeletionResult.lean)
leaves a 25-byte original unchanged on a miss. On a hit the
checked caller prepares a zero-count move with link +968. The
publication blocks after that call read the two overlapping
vectors before writing the original object, set its size to
four and restore the saved registers at the checked RET.
These local claims rely on the stated entry registers and
memory for each block.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalDeletionReadback`.

The [linked deletion return](../../BtcLean/Impl/ISA/X86/VerifyUnlockFindReturned.lean)
takes two unlocking pushes, the supplied P2PKH coin and a matching
key hash. It retains the earlier response quantifiers and a
concrete witness. The shortened case uses the measured final
memmove request, the existing resolved reply and the checked
publication. On a miss the original script survives intact.
The linked RET reaches EvalChecksig +552 with the independent
deletion bytes and count. Signature validation has yet to run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockFindReturned`.

The [signature temporary release](../../BtcLean/Impl/ISA/X86/VerifyUnlockEncoding.lean)
branches on the physical size of the completed signature push.
A signature of at most 27 bytes stays inline. The longer case
takes the checked free PLT and the fixture's resolved service.
The deterministic reply preserves memory and returns to +846.
The caller reloads the spilled count. With flags clear, either
deletion count reaches +648 with the same script, register
arguments and earlier response choices. The encoding checks
and transaction signature checker still have to run.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockEncoding`.

The [linked encoding tests](../../BtcLean/Impl/ISA/X86/VerifyUnlockEncodingPath.lean)
use the nonempty signature from the first vector, the key slot
from the second and flags zero. The actual branch tests bypass
the encoding policies. Both helpers check their saved guards
and return one, reaching EvalChecksig +662 and +685. The original
input vectors, base version and computed script code survive.
The statement retains the earlier response choices and supplies
a witness. It proves the saved checker address, leaving the
checker object and signature verification outside this prefix.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockEncodingPath`.

The [checker projection](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckerSite.lean)
stores the zero-bias table pointer at 0x4800. The address point
lies 16 bytes after the vtable base. Relative relocation
addends 1 and 7 of the pinned table give the ECDSA and verification
method slots. The linked ECDSA image and these words survive
the two calls that test the encodings. The fixture makes no claim
about the transaction fields of the checker. The endpoint remains
the public-key encoding return at +685.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSite`.

The [x86-64 checker instructions](../../BtcLean/Impl/ISA/X86/CheckerInstructions.lean)
cover the shift and word copy at +130 and +139, the cache push at
+356 and the comparison against tag 4 at +670. REP MOVSQ requires
a clear direction flag and disjoint ranges that fit in memory.
The cache push reads the original word at RBX +32 before writing
below RSP.
Replay with `lake build BtcLean.Impl.ISA.X86.CheckerInstructions`.

Core's [R12D multiplication](../../BtcLean/Impl/ISA/X86/ImulR12d.lean)
at SignatureHash +1911 reads the four-byte multiplier from the linked
instruction. The checked step multiplies modulo 2^32 and zero-extends
the result. It accesses no data and leaves the flags unknown. The
decoder rejects other operands, a changed width and inexact slices.

The [strict DER shift](../../BtcLean/Impl/ISA/X86/EvalConsensusShift.lean)
takes the high bit of DL at +225 and advances to +228. It preserves
the other 56 bits of RDX. The model retains only the zero flag from
the shift. The checks exclude other counts, register and memory
operands, prefixes and inexact slices. Reaching this site from the
original signature requires the preceding length and padding tests.

Core's [short INTEGER masks](../../BtcLean/Impl/ISA/X86/EvalPubKeyByteMasks.lean)
select the four-byte stores with AND DL,4 and AND SIL,4. The REX
prefix distinguishes SIL from the legacy high byte. Both copies test
AL with immediate two before their final two-byte stores. These four
sites have register-only effects with no data permission required.
The decoder checks reject the adjacent unsupported operands, modified
immediates, truncation and trailing bytes.

The [writer transfer](../../BtcLean/Impl/ISA/X86/CallRdx.lean)
takes the target from RDX and pushes the two-byte continuation.
The proof checks fifteen offsets across the transaction body, outpoint,
input, output, length, byte-slice and binary writers. The restricted
decoder still rejects FF D2. The extended decoder preserves the result
for every other exact slice, including CALL RCX, CALL R11 and the
unsupported FF D3. Caller proofs must establish reachability and
the actual target.
Replay with `lake build BtcLean.Impl.ISA.X86.CallRdx`.

The [binary dispatch checks](../../BtcLean/Impl/ISA/X86/BinaryDispatch.lean)
cover SHR EDX,19 at the linked size and fast writer offsets +22 and
+119. The R8 call at +1184 pushes +1187 without changing any other
register. Separate caller proofs must establish the target and reachability.
Replay with `lake build BtcLean.Impl.ISA.X86.BinaryDispatch`.

The [MOVQ store](../../BtcLean/Impl/ISA/X86/MovqStack.lean) at
BtcEncode +26 writes the low eight bytes of XMM15 to RSP+144.
The [register call](../../BtcLean/Impl/ISA/X86/CallR11.lean) at
+345 takes its target from R11 and pushes +348. The decoder adds
the two measured forms. Both end their blocks. Linked caller
proofs must establish the register contents and reachability.
Replay with `lake build BtcLean.Impl.ISA.X86.MovqStack BtcLean.Impl.ISA.X86.CallR11`.

The [register call](../../BtcLean/Impl/ISA/X86/CallRcx.lean)
at +163 of DoubleHashRaw ends the block, pushes the +165 link and
transfers to RCX. The only required data access is a writable slot
below RSP. The decoder accepts the exact pair `FF D1` and rejects
the tested prefixes and adjacent register calls. This proves the
instruction's behavior for any register contents. A caller proof
must still identify the entry in RCX.
Replay with `lake build BtcLean.Impl.ISA.X86.CallRcx`.

The [indirect-call check](../../BtcLean/Impl/ISA/X86/CallTable.lean)
decodes the two pinned bytes at +714 of EvalChecksig. It tests
truncation, prefixes and other operands and proves that the
call through RAX preserves the flags and all registers except RSP.
The stack write uses the next instruction address. Even if the
read and the push overlap, the target comes from the original memory.
Replay with `lake build BtcLean.Impl.ISA.X86.CallTable`.

The [x86-64 checker entry](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckerEntry.lean)
uses the saved receiver, the initialized table pointer and the
relocated first slot. The checked CALL pushes EvalChecksig +716.
It passes the original two vectors, the active script code and
version zero. Both possible deletion results are covered, as are
all earlier admissible comparison replies. The transaction fields
and the signature decision remain outside this result.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEntry`.

The [x86-64 shape test](../../BtcLean/Impl/ISA/X86/EvalCheckerShape.lean)
takes the observed first byte and pointer difference for a nonempty
key. The two byte ranges and the separate comparison against 4
select 33, 65 or the failure block. A matching length only permits
a key copy. Separate checked blocks establish the prologue and
the [guarded RET](../../BtcLean/Impl/ISA/X86/EvalCheckerReturn.lean).
The caller must supply the measured vector and restore the saved words.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalCheckerReturn`.

The [checked key copy](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckerKey.lean)
starts with the same two pushes and matching key hash. A matching
shape selects four or eight words. The checker copies the last
byte separately, reads the tag from its local buffer and reaches
the first signature load at +167. The caller supplies the clear
direction flag. The second allocation lies above the frame.
The proof covers tags 2, 3, 4, 6 and 7 without assuming a curve point.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerKey`.

The [signature request](../../BtcLean/Impl/ISA/X86/EvalCheckerSigRequest.lean)
uses the first vector's endpoints. The checker requests the full
signature length and saves a link to +229. The
[transfer blocks](../../BtcLean/Impl/ISA/X86/EvalCheckerSigTransfer.lean)
separate the one-byte store from the longer memmove call.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalCheckerSigTransfer`.

The [SignatureHash call](../../BtcLean/Impl/ISA/X86/EvalCheckerHashEntry.lean)
starts at +299 with a nonempty copy. R8 receives its last byte.
The checker reads the transaction and input index at offsets 8
and 20, puts the address of offset 24 into R9 and pushes the cache
word from offset 32. Version zero skips the witness amount test.
For a disjoint checker and 32-bit index the memory at R9 holds the
spent amount. The stack holds a null cache and a link to +393. The
callee's access, return, digest and signature verdict remain open.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalCheckerHashEntry`.

The [selected x86-64 caller](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyReach.lean)
supplies the transaction, input index and coin before VerifyScript.
The empty caller still loads the same ordered segment table over zero
bytes. The signature allocation requires the linked operator new
address, return link to +229 and the actual length in 1 through 520.
It supplies a distinct buffer. The one-byte path stores directly.
The longer path calls the linked memmove import. Both leave the same
local key, shortened signature and full hash-type byte at the mapped
SignatureHash entry. The functional ECDSA test on those local bytes
equals the selected clear-flags Script verdict under the block weight
bound and ordered coin hypotheses. The proof stops before the first
hash instruction. The hash computation, ECDSA call and successful
return still need execution proofs.

The [shared examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyExample.lean)
select input two, whose transaction has one output. A singleton 0x83
signature leaves an empty vector and selects the special value one.
A 520-byte push ending in 0x81 leaves 519 signature bytes and selects
an ordinary preimage. Both receive the same 64-bit amount.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockLegacyExample`.

The [linked x86-64 hash decision](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyBranch.lean)
continues from that same entry. Six pushes and 744 bytes of local
space account for a 792-byte frame. The proof checks both incoming
arguments, the thread guard, local slots and transaction header reads.
For each actual vector byte distance, shifting by three and multiplying
by the inverse of 13 or 5 yields its count of 104-byte inputs or
40-byte outputs. A selected input passes the bounds test. The method
selects the output count only for SINGLE.

The [two checked examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyDecisionExample.lean)
reach +2143 for 0x83 and +171 for 0x81. Under the block weight and
coin ordering conditions, the [functional check](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyDecisionTest.lean)
reads the saved checker, public key and signature pointers, current
script and full local method. It agrees with the selected Script
verdict with flags clear.

For [ordinary method one](../../BtcLean/Impl/ISA/X86/VerifyUnlockWriterReach.lean)
on x86-64, a matching P2PKH key with a recognized shape and two
unlocking pushes reaches the selected ordinary branch. The checked
instructions clear the workspace, run the SHA constructor and load the
version from the same transaction at offset 48. The actual first SHA
write reads four bytes from the caller's temporary and resumes at
`SignatureHash +262`. Its input equals the first four bytes of the
independent signing preimage. The first-write and incremental service
responses coincide on this initialized receiver. Each permits the full
4 KiB scratch region. The [witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockWriterWitness.lean)
preserves the transaction and checker fields, the saved words,
the locking script and the shortened signature. The Script comparison
here concerns the functional signing test. The machine has yet to write
the input count, complete the hash or verify the signature.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockWriterWitness`.

The [five-byte arm](../../BtcLean/Impl/ISA/X86/VerifyUnlockCompactWide.lean)
extends the same CompactSize helper to the full range of output counts
and script lengths. At 65536 the helper switches from FD with two bytes
to FE with four. Both writes use the actual count and independent SHA
scratch. The output writer calls the helper 48 bytes deeper than the
direct caller, so the preserved interval includes that extra depth.
The tests check 65535, 65536, 131072 and 1048576 at both stack locations.
Entry into this helper remains a separate obligation for each caller.

The [next checked call](../../BtcLean/Impl/ISA/X86/VerifyUnlockCountCall.lean)
computes the input count from the reached transaction's two vector
endpoints. [WriteCompactSize](../../BtcLean/Impl/ISA/X86/VerifyUnlockCompactRun.lean)
uses one direct SHA write for 0 through 252. Counts from 253 through
the caller bound of 32768 use one write for FD and another for the
little-endian word. The second call consumes the registers and memory
left by the first. Each write admits arbitrary contents in its own
4 KiB scratch area. The helper checks its guard and returns to
`SignatureHash +2130` with the count in RBP and in a four-byte local.

[The reached receiver](../../BtcLean/Impl/ISA/X86/VerifyUnlockCountWitness.lean)
buffers the exact prefix through the count. The checker, transaction,
script and guard are still live.
The [boundary checks](../../BtcLean/Impl/ISA/X86/VerifyUnlockCountExamples.lean)
read the scalar slices for 252, 253 and 32768. Both signed and altered
three-input fixtures reach the same five bytes, `01 00 00 00 03`.
Their expected Script tests differ. The linked input loop, remaining
preimage, digest and verdict lie beyond this return.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCountExamples`.

The [input loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputStart.lean)
sets its cursor to zero and keeps the selected index in a separate
four-byte slot. For any active cursor, the
[outpoint calls](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputPoint.lean)
read the transaction ID from the 104-byte input record and copy the
output index from offset 32 into the local word. Their two SHA calls
buffer the exact next 32 and four bytes of the signing preimage.
Each call has its own 4 KiB of scratch.

[The first iteration](../../BtcLean/Impl/ISA/X86/VerifyUnlockPointWitness.lean)
now reaches the script comparison at `SignatureHash +709` from the
same selected caller. The checker fields and transaction remain live.
[Both fixtures](../../BtcLean/Impl/ISA/X86/VerifyUnlockPointExamples.lean)
have 41 bytes buffered at this point. Both are signing input two
while serializing input zero. The expected Script tests differ.
The input scripts and sequences, remaining preimage, digest and
returned verdict lie beyond this comparison.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPointExamples`.

The [unselected record](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputOther.lean)
continues from the same comparison at +709. The empty script uses
one CompactSize write for zero. The size test skips the payload.
[The sequence call](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputSequence.lean)
uses the offset saved for the outpoint to read the same record's
original sequence. R14 advances before that call. The next comparison
returns to +324 below the count and exits to +960 at equality.

[The finite traversal](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputWalk.lean)
covers any interval of unselected inputs, with four scratch choices
per record. [From the count return](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputSelected.lean)
it runs up to the signing input. The selected outpoint adds 36 bytes.
R14 now equals the saved index and the matching branch reaches
`SignatureHash +397` with the checker and transaction still live.

[Both fixtures](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputSelectedExamples.lean)
reach the same 123-byte preimage prefix. The version and count take
five bytes, the first two records take 41 each and the third outpoint
takes 36. The selected script scan and later writes, digest and
returned verdict remain beyond this prefix.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockInputSelectedExamples`.

The [selected script](../../BtcLean/Impl/ISA/X86/VerifyUnlockScanCode.lean)
uses inline storage. Its initial OP_DUP byte distinguishes the
actual data from a pointer back to the object. The processed script
has 25 bytes, or four when FindAndDelete removes the hash push.

[Both passes](../../BtcLean/Impl/ISA/X86/VerifyUnlockScanWalk.lean)
execute the linked GetScriptOp call at every token and once more
at the empty suffix. The first counts zero separators, so the
length call receives the script's original size. The second
advances the iterator to the actual end, even when the hash payload
contains an opcode byte. The [payload call](../../BtcLean/Impl/ISA/X86/VerifyUnlockScanPayload.lean)
uses the saved start and the final iterator to submit the exact bytes.

After the selected sequence and any later records, the
[full input loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputsWitness.lean)
reaches `SignatureHash +960`. Every input has four independent
scratch choices. The selected script payload has an additional one.
Each call retains the 4 KiB scratch allowance. The checked frame
preserves the caller's saved registers and data outside the 4896-byte
nested scratch and local area.

[Both examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockInputsExamples.lean)
reach the same first 153 bytes of the 172-byte signing preimage.
The output records, lock time, method, digest and returned verdict
lie beyond this exit.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockInputsExamples`.

At `SignatureHash +960` the [output selector](../../BtcLean/Impl/ISA/X86/EvalLegacyOutputCount.lean)
reads the saved method and both original output pointers. The shift and
32-bit product put the complete vector length in R12 and RSI. The
[linked call](../../BtcLean/Impl/ISA/X86/VerifyUnlockOutputCount.lean)
writes its CompactSize encoding for any count through 131072 and
returns to +1929. The same selected checker and transaction supply
the measured fields and the independent preimage.
[Both signatures](../../BtcLean/Impl/ISA/X86/VerifyUnlockOutputCountExamples.lean)
reach a count of one and a 154-byte prefix.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockOutputCountExamples`.

The [output loop](../../BtcLean/Impl/ISA/X86/VerifyUnlockOutputWalk.lean)
walks the original 40-byte rows in order and skips the writer when
the count is zero. For each row the
[linked helper](../../BtcLean/Impl/ISA/X86/VerifyUnlockOutputRow.lean)
writes the copied eight-byte amount, calls CompactSize on the measured
script length and submits the external bytes only when nonempty.
Each possible SHA Write has independent 4096-byte scratch. The guard,
loop counters, selected caller and transaction survive the nested calls.
After every row, the checked RET reaches `SignatureHash +2089`.
[Both fixtures](../../BtcLean/Impl/ISA/X86/VerifyUnlockOutputsExamples.lean)
arrive at +981 with the first 164 of 172 preimage bytes buffered.
This result ends before the lock time, method and final SHA passes.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockOutputsExamples`.

The [two final field writes](../../BtcLean/Impl/ISA/X86/VerifyUnlockTrailerWritten.lean)
read the transaction lock time at +52 and the full saved method at
stack displacement 44. The writer reads the four-byte copies at
+136 and +128, returning to `SignatureHash +1013` and +1045.
[Both examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockTrailerExamples.lean)
reach the first Finalize setup with the same complete 172-byte
preimage before the first Finalize call.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockTrailerExamples`.

From `SignatureHash +1045` the
[double SHA](../../BtcLean/Impl/ISA/X86/VerifyUnlockDigestWritten.lean)
clears the saved 32-byte result, calls Finalize, executes the linked
[Reset](../../BtcLean/Impl/ISA/X86/EvalHashReset.lean), writes the
first digest and calls Finalize again. Both SHA services use the
existing receiver contracts and all 4096 bytes of scratch per call.
Reset reloads the original IV and returns its receiver in RAX.
The [saved register proof](../../BtcLean/Impl/ISA/X86/VerifyUnlockDigestLeave.lean)
uses the actual decision and the two memory bounds. The original
method-one return retains its signature and now supplies those
bounds to the shared argument readback.
The [shared SHA transfer](../../BtcLean/Impl/ISA/X86/VerifyUnlockDigestTransfer.lean)
uses the same checked call and original receiver as the method-one
proof. Reset and Write require their respective images, caller text,
saved arguments and measured live ranges independently of the method.
The [ordinary hash return](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyAllReach.lean)
keeps every earlier comparison response and every independent scratch
choice. Its final linked trace starts at +1107 and retires the guard,
six pops and RET to `CheckECDSASignature +393`. The restored pointers
supply the key, shortened signature and complete method-one digest.
[Both fixtures](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyAllExamples.lean)
read the fixed digest. The independent functional test gives opposite
results there.

The [ordinary public return](../../BtcLean/Impl/ISA/X86/VerifyUnlockAllPublic.lean)
continues from those actual operands through both parsers, the
compact initializer, normalization and verification. It quantifies
over every writer scratch family and every admitted first response.
The five cryptographic contracts admit replies and every such reply
continues to the matching checker result. The checked return restores
the caller at `0x5000` with the Boolean in RAX and the corresponding
status word. The [two examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockAllVerdicts.lean)
return to the restored caller. The signed example has RAX one and
status zero. The changed signature has RAX zero and status two.

The deepest writer reaches `0x6058`. Its
[read scope](../../BtcLean/Impl/ISA/X86/VerifyUnlockReadDepth.lean)
protects live code, stack objects and caller data outside the full
nested scratch. The earlier paths keep their original shallower
footprints. Both layouts prove the same public return condition.
The first hash response, remaining SHA calls and secp256k1 calls use
the existing service models. The result covers a matched P2PKH key
and two in-range 32-byte scalars starting with nonzero bytes, with
the original input bounds and clear flags.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockAllVerdicts`.

The [two ordinary parser failures](../../BtcLean/Impl/ISA/X86/VerifyUnlockAllRejected.lean)
start from the same reached hash continuation. If SEC1 parsing fails,
the verifier takes the direct failure return. If the key parses and
the signature consists only of method one, the compact initializer
runs before the DER routine rejects the empty body. Neither path
calls the scalar normalizer or signature verification service.
Each permitted parser reply leads to the checker, which consumes
the returned zero byte, releases the original copy and returns to
the interpreter. The [public witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockAllRejection.lean)
retains the selected digest, restored caller and status two for any
writer scratch family. Replay the matching-key examples with
`lake build BtcLean.Impl.ISA.X86.VerifyUnlockAllRejectedExamples`.

The [x86-64 short-form DER argument](../../BtcLean/Impl/ISA/X86/VerifyUnlockShortWide.lean)
allows each significant integer to occupy eight through 32 bytes.
The sequence length stays below 128. Each integer can have
independent leading zeros. Both values must be below the group
order. The same selected input, matching parsed key and two complete
pushes supply the ordinary SIGHASH_ALL and missing-output SINGLE
cases under their respective method and transaction conditions.

Both [checked scans](../../BtcLean/Impl/ISA/X86/EvalPubKeyShortScan.lean)
consume the measured zero prefixes. Eight-byte copies bypass the
middle loop. Larger copies use one through three aligned words.
The [second compact request](../../BtcLean/Impl/ISA/X86/VerifyUnlockShortPair.lean)
contains the two right-aligned fields and the untouched leading
zeros from initialization. The verifier compares the measured replies
to ECDSA on the original signature and digest. The two public
theorems retain the service contracts and caller restoration.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockShortWide`.

[Both x86-64 copies](../../BtcLean/Impl/ISA/X86/EvalPubKeyTinyCopy.lean)
also cover one to seven significant bytes. A single-byte field uses
one store. Two or three bytes use a trailing halfword. Four through
seven use two four-byte stores. Each overlapping store reads from
the original disjoint source.

[The public theorems](../../BtcLean/Impl/ISA/X86/VerifyUnlockTinyPublic.lean)
therefore cover one through 32 significant bytes per short-form
integer on the same two hash routes. For strict DER, the
[independent successful parse](../../BtcLean/Impl/ISA/X86/VerifyUnlockTinyStrict.lean)
supplies the bounds. The method-one [examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockTinyExamples.lean)
use concrete object representations. A padded high scalar accepts,
and two one-byte integers reject after parsing. Both give restored
caller registers and the public status for every admitted SHA scratch
choice. The runtime and crypto services remain explicit.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockTinyStrict BtcLean.Impl.ISA.X86.VerifyUnlockTinyExamples`.

[Four witness theorems](../../BtcLean/Impl/ISA/X86/VerifyUnlockTinyWitness.lean)
exhibit the reached public state, restored registers and status
for the short-form and strict signatures on both routes. On the
method-one route the significant fields are fixed before any
writer scratch choices.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockTinyWitness`.

[The shared x86-64 compact return](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictParsed.lean)
uses the two retained compact words. A direct success restores
the verifier from +782. A successful reset restores it from +408.
Strict framing supplies these words through its original theorem.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockStrictParsed`.

[Strict DER](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictTrace.lean)
on x86-64 also includes zero and out-of-range values. The checked
[zero scan](../../BtcLean/Impl/ISA/X86/EvalPubKeyStrictZero.lean)
consumes a single zero and leaves no bytes to copy. Either
oversized field selects the [reset](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictReset.lean).
When both widths fit, an out-of-range scalar first makes a
[failed compact request](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictTrial.lean).
The [service path](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictVerified.lean)
retains each actual key, compact, normalization and verification
reply, including the distinct return links for the direct and reset
calls. The runtime and cryptographic service contracts are unchanged.

With a matching parsed key and clear flags, the
[method-one](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictAllWitness.lean)
and [missing-output SINGLE](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictSingleWitness.lean)
witnesses require strict framing alone for the two INTEGERs.
The [four method-one examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockStrictExamples.lean)
return zero, restore the caller and write status two for each
scratch family on the same 172-byte signing message. They cover
two zero fields, the padded group order and either oversized field.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockStrictSingleWitness BtcLean.Impl.ISA.X86.VerifyUnlockStrictExamples`.

For [missing-output SINGLE](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacySingleReach.lean)
the two pinned loads and stores copy all thirty-two special digest
bytes. A matching guard permits the shared epilogue to restore the
saved registers and return to checker +393. The result, shortened
signature and public key are read from the same returned memory.
Their functional test agrees with the selected Script input.
The [singleton example](../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacySingleExample.lean)
checks that RAX addresses one followed by 31 zeros, R13 addresses an
empty vector, and the functional test and Script both reject.

The [public key verifier](../../BtcLean/Impl/ISA/X86/VerifyUnlockParserReach.lean)
starts from the actual +393 return. The checker compares the method
pointer at vtable offset 48, then calls the linked verifier directly.
The verifier measures a 33-byte or 65-byte key from its local tag.
The [request](../../BtcLean/Impl/ISA/X86/VerifyUnlockParserRequest.lean)
establishes the exact SEC1 input, linked entry, loaded context, stack,
output and permissions. The [reply](../../BtcLean/Impl/ISA/X86/VerifyUnlockParserReply.lean)
uses the actual key bytes. Callers allow arbitrary scratch and volatile
registers under this bounded crypto contract. A failed parse selects
the checked guard, pops and RET to checker +432 with RAX zero.

The [0x83 example](../../BtcLean/Impl/ISA/X86/VerifyUnlockParserExample.lean)
has a compressed key that fails the independent SEC1 parser. It
therefore returns before reaching the lax DER parser.

The [generator example](../../BtcLean/Impl/ISA/X86/VerifyUnlockDerExample.lean)
keeps the 0x83 singleton and uses a valid uncompressed key. The
verifier passes the shortened signature pointer and length to the
linked lax DER parser. Four checked vector stores clear the compact
input. Its crypto contract accepts exactly 64 zero bytes and returns
one with both scalars zero. The linked length test then rejects the
empty signature. Both checked returns restore their own saved words
and check their own guards. The verifier returns zero to checker +432.

[Empty signature rejection](../../BtcLean/Impl/ISA/X86/VerifyUnlockDerReach.lean)
covers both key outcomes for every matching parser response on this
missing-output SINGLE path.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockDerExample`.

The [checker cleanup](../../BtcLean/Impl/ISA/X86/VerifyUnlockDisposeReturn.lean)
reads the returned vector base and capacity. Sized delete receives
the same allocation and the full original byte count, even when the
shortened signature is empty. The saved result byte survives the
response. The linked checker restores its original frame and returns
zero to EvalChecksig +716. Both rejection paths reuse the checked
helper and interpreter returns. The early shape failure keeps the
original exact memory equality. The copy path protects the live
reads outside the extra scratch below the checker guard.

[Public rejection](../../BtcLean/Impl/ISA/X86/VerifyUnlockDisposeReach.lean)
covers a key with a matching hash and recognized shape under clear
flags, with no matching output at the SINGLE index. Either the key
fails SEC1 or the signature contains just the method byte. For every
admitted earlier response and parser reply, CHECKSIG leaves one
empty item and VerifyScript returns zero with error 2. The
[return witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockDisposeWitness.lean)
also gives an actual public RET and the same independent Script
rejection. The SEC1 and zero-input compact parser contracts and
the existing runtime services remain assumptions.

The [two examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockDisposeExample.lean)
use the third input, one output and method 0x83. A valid generator
key forces the empty DER branch. The malformed compressed key
rejects a nonempty signature whose DER pair parses successfully.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockDisposeExample`.

The [x86-64 signed input](../../BtcLean/Impl/ISA/X86/VerifyUnlockDerSigned.lean)
uses the same third input as the four hash returns. The verifier enters
the linked DER parser with a 70-byte body. After initializing its output
the parser reads both short INTEGER headers. Each value starts with a
nonzero byte and fits in 32 bytes. For each field, the caller writes the
two outer words and executes three iterations of the aligned copy loop.
The [readback proof](../../BtcLean/Impl/ISA/X86/EvalPubKeyDerBuffer.lean)
recovers the two fields in order at RDX. The second compact request uses
the same context and output object as the initializer.

The [service composition](../../BtcLean/Impl/ISA/X86/VerifyUnlockDerTrace.lean)
admits a response at each of the three calls and covers every admitted
reply for the two in-range fields. The [checked DER return](../../BtcLean/Impl/ISA/X86/VerifyUnlockDerParsed.lean)
reaches verifier offset 165 with one in RAX, both local objects intact
and the digest pointer restored. The SEC1 and compact contracts assume
a faithful representation. The independent Script rule accepts the
example.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockDerSigned`.

The [x86-64 signature services](../../BtcLean/Impl/ISA/X86/VerifyUnlockSecpTrace.lean)
resume the verifier at offsets 187 and 208. Normalization updates the
second scalar in place in the 64-byte signature object. Verification
reads the original key, normalized signature and 32 bytes returned by
the linked hash routine. The caller proves the actual entries, operands,
permissions, nonvolatile registers and service frames. The common
mathematical contracts specify the primitives. Each request has a reply,
and every permitted response leads to the same Boolean verdict.

The [checker return](../../BtcLean/Impl/ISA/X86/VerifyUnlockSecpSigned.lean)
reaches offset 432 with the original caller registers, stack and result
in AL. The signed input returns one and its independent Script verdict
is true. This proof ends before checker cleanup and the public success
return. It still requires the missing-output SINGLE branch.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockSecpSigned`.

The [x86-64 checker cleanup](../../BtcLean/Impl/ISA/X86/VerifyUnlockResultDelete.lean)
saves just the low byte of the verifier result. It submits the original
capacity, including the removed method byte, to the existing sized-delete
service. The [checker epilogue](../../BtcLean/Impl/ISA/X86/VerifyUnlockResultReturn.lean)
reloads this byte and returns zero or one to the helper at offset 716.
The checker and helper return predicates carry the observed bit. They
default to false for the earlier rejection and malformed-key proofs.

The [signed example](../../BtcLean/Impl/ISA/X86/VerifyUnlockResultSigned.lean)
reaches offset 13704 of EvalScript with one in EAX for execution success
and one at the caller's signature result slot. The independent Script
rule accepts the same input. Both original inputs are still on the
stack. This result stops before the interpreter pops them and pushes
the Boolean for the public return.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockResultSigned`.

The [x86-64 public verdict](../../BtcLean/Impl/ISA/X86/VerifyUnlockPairReach.lean)
continues from the same ECDSA return. The checker saves the low
byte before calling sized delete with the original allocation size.
The helper returns to EvalScript at +13704 with a separate execution
status and result byte. The interpreter releases the public key and
signature in that order.

On success the [allocator request](../../BtcLean/Impl/ISA/X86/VerifyUnlockTrueRequest.lean)
asks for one byte at the saved link +13923. EQUALVERIFY already freed
that byte. It lies outside the reader, the original operands and all
four header slots. The [copy](../../BtcLean/Impl/ISA/X86/EvalCheckerRejoinTrue.lean)
reads the initialized true vector and writes one byte. On failure the
interpreter publishes the empty vector and skips allocation.

The [interpreter return](../../BtcLean/Impl/ISA/X86/VerifyUnlockTrueEval.lean)
preserves the main stack while deleting the reader. VerifyScript scans
that stack at +523. On the true path it reloads the saved flags from
the original [locking call](../../BtcLean/Impl/ISA/X86/VerifyUnlockCallerStart.lean).
With the template checks disabled it deletes the byte, frees the
96-byte header allocation and returns one with status zero. The empty
item needs only the array delete. Its public return is zero with error 2.

The [joint witness](../../BtcLean/Impl/ISA/X86/VerifyUnlockPairWitness.lean)
connects all five crypto replies to one checked public return. The
[examples](../../BtcLean/Impl/ISA/X86/VerifyUnlockPairExamples.lean)
use the third input and method 0x83. Both keys and signatures parse.
The valid signature passes the independent Script check. The invalid
one fails the ECDSA equation and gives the same rejection in Core.

The weighted theorem assumes a matching key hash and a parsable key.
It covers missing-output SINGLE with two 32-byte scalar fields, each
below the group order and starting with a nonzero byte. The original
runtime and crypto service contracts and faithful representations
still apply. Ordinary digest construction, other encodings and other
Script flags are outside this result.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockPairExamples`.

The [x86-64 checker rejection](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckerReject.lean)
uses the key at the second vector position. Every matched input
pair reaches the tag and length decision. A key with the wrong
shape fails the independent SEC1 parser, and the method restores
the saved registers and returns zero to EvalChecksig +716.
This decision precedes transaction access. The caller still has
to consume the returned byte.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReject`.

For the same key shape failure, EvalChecksig stores a zero in its
output byte. Both possible script lengths select inline storage.
The checked epilogue restores the saved registers and returns one
to EvalScript +13704. The opcode still has to consume both inputs
and put the false value on the stack.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDone`.

From the successful helper return with a false signature result,
EvalScript releases the key before the signature. Each checked call
reads the original allocation size. The modeled delete resumes at
the pushed link. At +13830, all four slots are free and the reader
retains its full capacity. The Boolean has yet to be pushed.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEmpty`.

For a matching public key with an invalid tag or length, the
interpreter reads its zero result byte and selects the initialized
false vector. Both zero-length branches skip allocating and copying
payload bytes. The checked opcode test reaches the ordinary depth
check. At +723 the stack contains one empty vector in four slots.
The final interpreter and verifier returns remain separate steps.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerStack`.

For a matching public key with an unsupported tag or length,
`X86.Verify.SequencePool.KeyHash.rejectKeyEval` follows the checked
end of the locking script, the modeled release of the full 20-byte
reader, the guard check and the linked RET to VerifyScript +523.
The status word is zero and RAX is one. The only item in the
four-slot main stack is empty. The verifier still has to test it.
`existsRejectedEval` exhibits a run with those same observations.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEval`.

[The x86-64 verifier return](../../BtcLean/Impl/ISA/X86/VerifyUnlockCheckerVerdict.lean)
pairs `scriptCheck` on the selected input and coin with the linked
return for an unlocking script of two nonempty pushes, flags clear
and a matching public-key hash. A key outside the accepted tag and
length combinations fails before the checker reads transaction data.
The verifier reads the empty header, records SCRIPT_ERR_EVAL_FALSE,
skips the null payload and issues the 96-byte array release to the
modeled service. The checked RET restores the saved registers and
returns zero in RAX with status 2. `BadShapeRejects.witness` supplies
a reached return. Keys of the accepted shapes remain outside this
claim.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyUnlockCheckerVerdict`.

[X86.Verify.returns_zeroNops](../../BtcLean/Impl/ISA/X86/VerifyZeroNops.lean)
allows zero through 201 trailing OP_NOPs. The initial stack
copy preserves the script object, script bytes, reader and
dispatch table. Each [iteration](../../BtcLean/Impl/ISA/X86/EvalNopLoop.lean)
calls the linked GetScriptOp, increments the operation count
and uses the signed displacement in entry 18 to reach the
OP_NOP branch. The empty item remains on the stack. The verifier
releases the 24-byte allocation and returns false with status 2
if requested. The proof uses the same flag restrictions as OP_0
and checks the extra live reads through
[ZeroNopInputs](../../BtcLean/Impl/ISA/X86/VerifyZeroNops.lean).
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyZeroNops`.

[X86.Verify.returns_numberSuffix](../../BtcLean/Impl/ISA/X86/VerifyNumberSuffix.lean)
joins the numeric push to a loop over zero through 201 OP_NOPs.
GetScriptOp reads the next byte on each iteration. The operation
count advances while the original one-byte payload stays live.
VerifyScript reads the same locking script for the P2SH and witness
checks. With an empty scriptSig, SIGPUSHONLY and CLEANSTACK off,
and witness verification implying P2SH, it returns success unless
the selected input supplies an unexpected witness. Both releases
occur before RET. Requested status is zero or 42 respectively.
Replay with `lake build BtcLean.Impl.ISA.X86.VerifyNumberSuffix`.

[VerifyOverZero](../../BtcLean/Impl/ISA/X86/VerifyOverZero.lean)
and [VerifyOverNumber](../../BtcLean/Impl/ISA/X86/VerifyOverNumber.lean)
follow the operation-limit branch after OP_0 or OP_1 through OP_16
and exactly 202 OP_NOPs. EvalScript stores 202 before dispatch
and returns false. VerifyScript takes the failure branch and
frees the stack vector, also releasing the payload for positive
constants. The requested status stays 6. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyOverZero BtcLean.Impl.ISA.X86.VerifyOverNumber`.

[EvalItemScripts](../../BtcLean/Impl/ISA/X86/EvalItemScripts.lean)
starts at the x86-64 Core EvalScript entry for OP_0 with MINIMALDATA
off or OP_1 through OP_16, then zero through 9,999 OP_NOPs.
The initial stack is empty. The allocation contracts supply the
stack element and, for positive numbers, its one-byte payload.
[The loop](../../BtcLean/Impl/ISA/X86/EvalItemRun.lean) relates the
remaining bytes, item and count to the independent interpreter.
The first excess operation fails even when more OP_NOPs follow.
Both returns keep the singleton available for caller cleanup.
This theorem ends at EvalScript. VerifyScript has separate proofs.
Replay with `lake build BtcLean.Impl.ISA.X86.EvalItemScripts`.

[X86.Verify.retire](../../BtcLean/Impl/ISA/X86/VerifyReturn.lean)
checks the final canary and RET at the common epilogue starting
at offset 836. It returns the low 32 bits of R12, restores the
caller's saved registers and leaves memory unchanged. The empty
rejection proof also uses this epilogue.

[X86.Verify.shortP2SH and shortWitness](../../BtcLean/Impl/ISA/X86/VerifyShapes.lean)
follow the two linked predicates from entry through RET for scripts
of zero through three bytes. The inline sizes are 0 through 3 and
the external sizes are 29 through 32. Neither branch needs access
to the payload. The proofs check the thread canary and limit writes
to 24 bytes for IsPayToScriptHash and 72 bytes for IsWitnessProgram,
below the pushed link. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyShapes`.

[X86.Verify.numberP2SH and numberWitness](../../BtcLean/Impl/ISA/X86/VerifyNumberShapes.lean)
derive the bytes each linked query reads from the caller's script
range. At length 23 an opcode between 81 and 96 cannot be OP_HASH160.
At lengths 4 through 42 it is a candidate witness version, but the
following OP_NOP encodes 97 where the program needs a length of
two through forty. Both queries return false and preserve the caller
frame for both storage layouts. Replay with
`lake build BtcLean.Impl.ISA.X86.VerifyNumberShapes`.

[Verify.shortP2SH and Verify.shortWitness](../../BtcLean/Impl/ISA/RV64/VerifyShapes.lean)
prove that the linked IsPayToScriptHash and IsWitnessProgram helpers
return false for zero through three bytes. These lengths have raw sizes
0 through 3 inline or 29 through 32 externally. Both helpers read the
size without loading any payload byte. The P2SH helper spills into a
32-byte frame. The witness helper uses 96 bytes and saves a register
before the size load, so the size field and guard pointer must avoid
these spills. Both helpers check the guard and restore the caller.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyShapes`.

[Verify.P2SH.returns_matches](../../BtcLean/Impl/ISA/RV64/P2SH.lean)
checks IsPayToScriptHash on any represented script with length below
2³¹. The [size test](../../BtcLean/Impl/ISA/RV64/P2SHSize.lean)
selects raw size 23 inline and 52 with an external buffer. Only those
two cases proceed to the [byte tests](../../BtcLean/Impl/ISA/RV64/P2SHCheck.lean)
for OP_HASH160, a direct 20-byte push and OP_EQUAL. The middle 20
bytes are arbitrary. The result agrees with the independent
[Script predicate](../../BtcLean/Script/Spend/WitnessProgram.lean).
The caller regains its saved registers and all reads outside the
32-byte frame. This proves template recognition. Executing the
redeem script remains open.
Replay with `lake build BtcLean.Impl.ISA.RV64.P2SH`.

[Verify.Witness.decideHeader](../../BtcLean/Impl/ISA/RV64/WitnessDecision.lean)
follows the linked IsWitnessProgram from entry on either prevector
layout. The [size test](../../BtcLean/Impl/ISA/RV64/WitnessSize.lean)
allows lengths 4 through 42. The
[inline](../../BtcLean/Impl/ISA/RV64/WitnessInline.lean) and
[external](../../BtcLean/Impl/ISA/RV64/WitnessExternal.lean) paths
each compare the version opcode and the direct push length. The
[decision](../../BtcLean/Impl/ISA/RV64/WitnessHeader.lean) agrees
with the version returned by Script.witnessProgram?.

For every script where the parser finds no program, `returns_none`
proves the helper returns false, checks the guard, restores the saved
registers and preserves all reads outside the 96-byte frame. This path
has no runtime calls. On a match the proof reaches the version store
with the decoded value and the original output pointers.
Replay with `lake build BtcLean.Impl.ISA.RV64.WitnessDecision`.

[Verify.Witness.afterNew](../../BtcLean/Impl/ISA/RV64/WitnessCopied.lean)
starts at the allocation continuation with the source, length and
destination vector in saved registers. The allocation is fresh and
the caller has initialized the vector with a null start pointer.
The [byte loop](../../BtcLean/Impl/ISA/RV64/WitnessCopy.lean) checks
each read and write and terminates when the output cursor reaches
the allocation end. The [three stores](../../BtcLean/Impl/ISA/RV64/WitnessInstall.lean)
publish the exact program and the helper skips sized delete.
The [shared return](../../BtcLean/Impl/ISA/RV64/WitnessReturn.lean)
checks the guard and restores the saved registers. The caller gets
one in a0 and all live reads outside the header keep their values
from the allocation response.
Replay with `lake build BtcLean.Impl.ISA.RV64.WitnessCopied`.

[Verify.Witness.returns_some](../../BtcLean/Impl/ISA/RV64/WitnessProgram.lean)
connects the entry and return for every matching script on either
storage layout with a null initial vector pointer. The linked code
[writes the version](../../BtcLean/Impl/ISA/RV64/WitnessSelect.lean),
reloads the original script size, skips the two header bytes and
[requests exactly 2 through 40 bytes](../../BtcLean/Impl/ISA/RV64/WitnessRequest.lean)
according to the parsed program length. The trace identifies the
operator new entry at the same load bias as IsWitnessProgram.

The [runtime contract](../../BtcLean/Impl/ISA/RV64/WitnessInputs.lean)
requires a successful response at that reached call with fresh aligned
readable and writable storage. It preserves the saved registers and
live bytes. The [continuation](../../BtcLean/Impl/ISA/RV64/WitnessResume.lean)
uses the original program, still in memory. The returned version,
copied bytes and true Boolean follow from execution. Live reads
outside the 96-byte frame, version and vector header retain their
original values. Executing the witness spend remains open.
Replay with `lake build BtcLean.Impl.ISA.RV64.WitnessProgram`.

[CoreSpendCheck](CoreSpendCheck.lean) separately runs 56 cases with
both storage layouts where possible. It varies the opcode, program
size and direct push length. On a match it executes the linked
operator new with a synthetic malloc response, then checks every
output byte, the header, version, return value and saved registers.
Run `lake env lean --run Verification/ISA/CoreSpendCheck.lean`.

[Verify.clearProgram](../../BtcLean/Impl/ISA/RV64/VerifyTemplates.lean)
checks initialization of the temporary program and the witness flag
branch at offset 646. With witness enabled, `invokeWitness` supplies
the locking script, version and program addresses. A false return
with P2SH enabled leads to offset 878. With only P2SH enabled the
verifier clears the match word itself. Both paths use `invokeP2SH`
and supply the same false match word at the second call. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyTemplates`.

### Deciding whether the witness is unexpected

[Verify.chooseShort](../../BtcLean/Impl/ISA/RV64/VerifyBranches.lean)
starts after clearing the temporary program. The witness flag implies
P2SH and CLEANSTACK is off. Both flags clear means immediate acceptance.
P2SH alone calls its predicate. With both flags set, Core calls the
witness predicate before P2SH. Each [linked predicate](../../BtcLean/Impl/ISA/RV64/VerifyTemplateCalls.lean)
executes through its return. The [shared frame](../../BtcLean/Impl/ISA/RV64/VerifyTemplateFrame.lean)
covers the 96 bytes below the stack pointer and three slots above it,
leaving the main stack header and its copy intact. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyBranches`.

[Verify.afterP2SH](../../BtcLean/Impl/ISA/RV64/VerifyWitness.lean)
starts at the return from a failed P2SH template test. The policy
flag CLEANSTACK is off. If witness enforcement is on and the script
was not a witness program, Core compares the begin and end pointers
of the witness vector. Each element occupies 24 bytes, even an empty
byte string. Only a vector with no elements passes the comparison.
With witness checking disabled the verifier skips both reads.

[Verify.publish](../../BtcLean/Impl/ISA/RV64/VerifyVerdict.lean)
checks both status paths through the jump to the stack destructor.
Acceptance clears the optional error. An unexpected witness writes
42 if the output exists and always clears the verdict. Both paths
require an empty stack copy and a null witness program allocation.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyWitness`.

### Returning with one stack element

[Verify.returns_sequenceOverLimit](../../BtcLean/Impl/ISA/RV64/VerifyStackExcessSpend.lean)
checks the failed locking return on RV64. VerifyScript releases
every occupied item and the array before returning false. The
optional status word lies outside the 112-byte helper area so
the caller can read the stack size error after the releases.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyStackExcessSpend`.

[Verify.returns_sequence](../../BtcLean/Impl/ISA/RV64/VerifySequenceSpend.lean)
checks both interpreter calls, the last item, witness handling
and the verifier return. The scriptSig is empty. The locking script
has one to 1,000 complete pushes of 1 to 520 bytes each, up to
10,000 bytes in total. The caller provides the loaded images,
ABI state, live ranges and runtime responses at reached calls.
The independent evaluator supplies the expected verdict. Replay
with `lake build BtcLean.Impl.ISA.RV64.VerifySequenceSpend`.

[Verify.finishSequence](../../BtcLean/Impl/ISA/RV64/VerifySequenceFinish.lean)
starts at a successful locking interpreter return. It derives the
occupied slots from the ordered result, tests the last payload and
follows the selected branch to the caller. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifySequencePushed`.

[Verify.MainStack.test](../../BtcLean/Impl/ISA/RV64/VerifyStackTest.lean)
reads the final payload at the occupied end of the stack. A false
value takes the direct status 2 path. A true value on the template
miss path gives status 42 for an unexpected witness and 0 otherwise.
The verifier releases every payload and the full array on both paths.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyStackReturn`.

[Verify.finishStack](../../BtcLean/Impl/ISA/RV64/VerifyStackFinish.lean)
starts at +380 with the saved stack empty. Each checked call releases
one payload while keeping the remaining headers and data live. The
final delete uses the entire array capacity, including spare slots.
The proof takes the verdict already in the registers as input.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyStackFinish`.

[Verify.finishTwo](../../BtcLean/Impl/ISA/RV64/VerifyPairFinish.lean)
checks both payload releases at the same return site, then releases
the 48-byte array. The [live spans](../../BtcLean/Impl/ISA/RV64/VerifyPairRelease.lean)
exclude each allocation when its turn comes. Both status paths
preserve the result through the guard and final return. The false
branch reports status two without reaching the witness test.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPairOutcome`.

[Verify.finishOne](../../BtcLean/Impl/ISA/RV64/VerifyRelease.lean)
starts at verifier offset 380 with the verdict in s5, an unallocated
copy and a single element occupying the entire 24-byte vector. The
[destructor](../../BtcLean/Impl/ISA/RV64/VerifyDestroy.lean) skips a
null payload or calls sized delete on the buffer with its capacity.
It then frees the vector. The two links are offsets 448 and 472.

`Releases` requires a response only at a reached, mapped sized delete
entry with the exact pointer, size, link and aligned stack. The caller
must own the allocations. A response may change volatile registers and
freed storage. It preserves the active frame, code, guard, other live
bytes and, for the first call, the vector itself. The last checked
instructions verify the canary, restore the caller and return the
original verdict. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyRelease`.

[Verify.returnDecision](../../BtcLean/Impl/ISA/RV64/VerifyDecision.lean)
composes the status and destructor paths. A supplied error slot must
be writable, live across the releases and separate from the guard,
frame and vector header. The returned code then agrees with the
decision and all other live bytes retain their earlier contents.
This theorem starts after the final branch. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyDecision`.

[Verify.finishShort](../../BtcLean/Impl/ISA/RV64/VerifyShort.lean)
checks the full suffix from the true stack branch at offset 646 to
the caller. [Verify.routeShort](../../BtcLean/Impl/ISA/RV64/VerifyRoute.lean)
preserves the two stack headers, saved registers and saved guard
copy while initializing the temporary program and following the
three flag combinations. `finishShort` also requires that the guard
itself lie outside those writes. The result is false exactly when witness enforcement
is enabled and the witness is nonempty. The theorem assumes a short
script, one main stack element, an empty copy and the explicit
release contracts. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyShort`.

### From the locking script call to the RV64 verdict

[Verify.reachPk](../../BtcLean/Impl/ISA/RV64/VerifyEmpty.lean)
starts at VerifyScript entry with an empty unlocking script. It
selects the supplied pointer or the address of Core's static empty
witness, calls EvalScript on the empty script and saves the P2SH bit
at stack offset eight. The selected address stays in s2. A separate
`WitnessView` relates the vector cursors to the input witness.
Both stack headers are empty
at the second interpreter entry. This path includes four resolved
zero fills and makes no assumption about the locking script length.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyEmpty`.

[Locking.program](../../BtcLean/Impl/ISA/RV64/VerifyLocking.lean)
shows that the second interpreter receives the original coin's bytes
and prevector in either layout. The verifier, interpreter and optional
error slot are separate from these inputs. The code map still contains
the original reader and the initialized guard values are unchanged.

[Suffix.continuation](../../BtcLean/Impl/ISA/RV64/VerifySuffix.lean)
uses that representation, the witness vector cursors and the saved
registers to establish the checks after a one-byte locking script.
The selected witness address is determined by the original argument.
Witness enforcement requires P2SH. This path requires SIGPUSHONLY
and CLEANSTACK to be off. Other policy bits are unrestricted here.
The [frame calculation](../../BtcLean/Impl/ISA/RV64/VerifyTemplateEntry.lean)
shows the last 96 bytes of the interpreter frame and the first 24
bytes of the verifier frame cover the template checks. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifySuffix`.

[Verify.fromPositivePk](../../BtcLean/Impl/ISA/RV64/VerifyFromPk.lean)
starts at the second EvalScript entry, with the verifier's return link
at offset 328. The selected coin has a one-byte OP_1 through OP_16
locking script. The selected input has an empty unlocking script. The
linked interpreter pushes the encoded number, and the verifier returns
the Boolean computed by `scriptCheck flags coins i tx`. The error slot,
if supplied, receives zero or 42.

The [continuation](../../BtcLean/Impl/ISA/RV64/VerifyContinuation.lean)
requires the saved caller registers, selected witness, P2SH bit and
empty stack copy at this call. The [frame proof](../../BtcLean/Impl/ISA/RV64/VerifyPositiveFrame.lean)
keeps the copy, flag and saves across the push. The [live data proof](../../BtcLean/Impl/ISA/RV64/VerifyPositiveData.lean)
protects the linked images, size field, guard and witness cursors.
The two allocation responses must provide fresh storage of one and
24 bytes. `ReleasePair` permits the corresponding two sized deletes
after the checked verifier reaches its destructor. The allocation
calls protect the interpreter frame while it is active. The releases
protect a smaller set that includes the verifier frame, guard, code
and optional status. They can reuse the retired interpreter and
template slots. Neither contract supplies the verdict.

[Numeric.positive](../../BtcLean/Impl/ISA/RV64/VerifyNumeric.lean)
derives the empty main stack from the first interpreter return.
The serializer and insertion helper read the same guard cell, call
the same allocator and retain their original code and constants.

[Verify.returns_positive](../../BtcLean/Impl/ISA/RV64/VerifyPositiveSpend.lean)
starts at the linked VerifyScript entry. It checks both interpreter
calls, the stack test, template branches, witness decision and cleanup
through the original return. The caller gets the selected input's
`scriptCheck` verdict, its saved registers and the original values of
all reads kept live outside the reserved frames and optional status.
The four fills and the two allocation and release pairs use one response
function. Its contracts apply at the reached calls. The proof assumes
the script and witness representations, image maps, initialized guards,
permissions and flag conditions above. It uses the local RV64 step
relation. Sail correspondence for this trace remains open.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPositiveSpend` and
`lake env lean Verification/ISA/PathAudit.lean`.

[Verify.returns_zero](../../BtcLean/Impl/ISA/RV64/VerifyZeroSpend.lean)
starts at the same linked entry with an empty scriptSig and OP_0
as the selected coin's scriptPubKey. SIGPUSHONLY and MINIMALDATA
are off. Both interpreter calls succeed. The verifier can reject
the empty byte vector without inspecting the witness contents.
[Zero.inputs](../../BtcLean/Impl/ISA/RV64/VerifyZeroEntry.lean)
supplies the copy helper's code, constants and empty stack.
[Zero.cleanup](../../BtcLean/Impl/ISA/RV64/VerifyZeroFrame.lean)
checks that the saved registers, guard and delete target survive.
[Verify.returnFalse](../../BtcLean/Impl/ISA/RV64/VerifyFalse.lean)
reports error two if requested. The null payload skips the first
delete. The single release frees the 24-byte element.

[Verify.returns_zeroNops](../../BtcLean/Impl/ISA/RV64/VerifyZeroNops.lean)
extends this path to OP_0 followed by one through 201 OP_NOPs.
The [loop](../../BtcLean/Impl/ISA/RV64/EvalCopyLoop.lean) retains
the copied element and the script position while each reader
and dispatch call advances the operation count. The script bytes,
script object, reader code and dispatch table stay live across
the allocation. The proof uses the same four fills, allocation
and sized release as the single OP_0 path. It checks status 2
when a status pointer is present.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyZeroNops`.

[Verify.returns_numberSuffix](../../BtcLean/Impl/ISA/RV64/VerifyNumberSuffix.lean)
preserves the allocated positive number across zero through 201
OP_NOPs. The live reader, dispatch table and script remain outside
the serializer's scratch frame. The same script supplies both
template checks. With an empty scriptSig, the verifier returns
success or reports an unexpected witness according to the selected
input and flags. The proof keeps the memset, allocation and release
responses explicit and checks the two sized releases and return.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyNumberSuffix`.

[Verify.returns_zeroOverLimit](../../BtcLean/Impl/ISA/RV64/VerifyZeroOverLimit.lean)
follows the four zero fills, the 24-byte allocation for the empty
item and the loop over the first 201 OP_NOPs. The next token takes
the count to 202. EvalScript reports error six when requested and
returns false. VerifyScript skips the truth check, releases the
item and returns false for the same selected input as `scriptCheck`.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyZeroOverLimit`.

[Verify.returns_numberOverLimit](../../BtcLean/Impl/ISA/RV64/VerifyNumberOverLimit.lean)
keeps the one-byte positive number live up to the first excess
OP_NOP. The count error preempts the truth and template checks.
The verifier releases the one-byte payload and 24-byte element
and returns false with status six when requested. This path needs
no witness vector.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyNumberOverLimit`.

The result is zero and agrees with `scriptCheck` for any witness.
The runtime supplies four fills, one allocation and one matching
release. The caller recovers all live reads outside the 720-byte
verifier frame, 1,744-byte interpreter frame, 112-byte helper area
and optional error word. Replay with
`lake build BtcLean.Impl.ISA.RV64.VerifyZeroSpend` and
`lake env lean Verification/ISA/PathAudit.lean`.

### Oversized first push on RV64

[Verify.returns_oversize](../../BtcLean/Impl/ISA/RV64/VerifyOversizeSpend.lean)
starts at the pinned Core verifier with an empty scriptSig and
SIGPUSHONLY off. The locking script fits within 10,000 bytes and
begins with a complete push of more than 520 bytes. The suffix,
witness and payload contents are arbitrary. The selected input's
[scriptCheck](../../BtcLean/Impl/ISA/Spend/Oversize.lean) returns false.

The [interpreter](../../BtcLean/Impl/ISA/RV64/EvalOversizeReturn.lean)
reads the first token and allocates its buffer. The
[size test](../../BtcLean/Impl/ISA/RV64/EvalRejectSize.lean)
uses the two stored pointers. It reports status 5 before any stack
insertion. The runtime supplies four resolved fills, the reader's
allocation and its matching sized delete. The
[release contract](../../BtcLean/Impl/ISA/RV64/EvalDiscard.lean)
permits changes to the freed bytes and all 112 bytes of the retired
reader frame. The caller recovers its saved registers, optional
status and protected reads outside the three frames and status slot.
The proof requires the stated mappings, permissions, initialized
guards and live spans. It uses the local checked RV64 semantics.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyOversizeSpend`
and `lake env lean Verification/ISA/PathAudit.lean`. The
[finite replay](CoreSpendCheck.lean) checks eight returns with
PUSHDATA2 and PUSHDATA4, both error pointer choices, an unexpected
witness and suffixes including a truncated push. It overwrites the
old link and payload during release.

### A single nonempty data push on RV64

[Verify.pairTest](../../BtcLean/Impl/ISA/RV64/VerifyPairStart.lean)
checks the locking interpreter call and the truth scan of the second
entry at offset 24. Both payloads and the relocated array remain
allocated. Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPairStart`.

[Verify.returns_pair](../../BtcLean/Impl/ISA/RV64/VerifyPairSpend.lean)
returns status 2 for a false second payload. A true top yields
status 0 on success or 42 for an unexpected witness. `PairResources`
supplies the runtime responses at the calls the verifier reaches.
Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPairSpend`.

[Verify.returns_payload](../../BtcLean/Impl/ISA/RV64/VerifyPushSpend.lean)
starts at the pinned verifier with an empty unlocking script. The
selected coin has one data push of 1 to 520 bytes. This includes
direct pushes and all three explicit length encodings. SIGPUSHONLY,
MINIMALDATA and CLEANSTACK are off. The witness and P2SH bits match
the input flags and witness enforcement requires P2SH.

The [first opcode](../../BtcLean/Impl/ISA/Spend/Payload.lean) excludes
both templates. The [linked truth scan](../../BtcLean/Impl/ISA/RV64/VerifyPushTest.lean)
checks the stack copy after the reader allocation has been released.
An all-zero vector or negative zero selects status 2 even if the
witness is unexpected. On true data the verifier checks the original
script when a template rule is enabled. A forbidden nonempty witness
selects status 42. Otherwise the verifier accepts with status 0.

The [entry conditions](../../BtcLean/Impl/ISA/RV64/VerifyPushEntry.lean)
cover the loaded images, resolved slots, initialized guards, memory
permissions and live ranges for the represented calls. The four fills,
three allocations, optional memmove and three releases share a response
function. The [last two releases](../../BtcLean/Impl/ISA/RV64/VerifyPushReturn.lean)
free the payload and its 24-byte header in order. The return preserves
the saved registers and caller-protected reads outside the verifier,
interpreter, 144-byte helper area and optional status field.

Replay with `lake build BtcLean.Impl.ISA.RV64.VerifyPushSpend` and
`lake env lean Verification/ISA/PathAudit.lean`. The [finite replay](CoreSpendCheck.lean)
checks 36 verifier returns per architecture. [EngineCheck](EngineCheck.lean)
also runs 12 single pushes in three modes on each btcd pin. Each
set covers P2SH alone and P2SH with WITNESS enabled for both empty
and unexpected nonempty witnesses. The cases include a 24-byte
payload, a 520-byte negative zero and both storage layouts.
The theorem uses the local checked RV64 semantics. Agreement with
Sail for the full verifier trace remains open.

### Agreement on the empty pair

[Spend.agree_empty](../../BtcLean/Impl/ISA/Spend/EmptyAgreement.lean)
binds the four returns to one selected transaction input and its spent
coin. It proves one Boolean verdict equals both `false` and
`scriptCheck flags coins i tx`. It retains a checked return for each
entry state, including the two conversion calls and four resolved
fills above. Each btcd error makes the caller reject regardless of
the continuation supplied for Execute.

The four `EmptyEntry` predicates describe only the data these paths
need. They do not require a complete transaction in every address
space. The input count and index matter to the constructors. The
verifiers observe empty script lengths. No execution inspects the
witness elements. Full input representation, a general flag encoding,
four-way agreement on nonempty spends and RV64 Sail correspondence remain
open. Run `lake build BtcLean.Impl.ISA.Spend.EmptyAgreement` and
`lake env lean Verification/ISA/PathAudit.lean` to check the theorem
and its dependencies on all four binary returns.

Reducing the full 23,650-byte symbol at each store exhausted a 3,500 MB
Lean trial. [RegionLiteral](../../BtcLean/Impl/ISA/RegionLiteral.lean)
quotes a short range once. It requires a byte array at elaboration
time. The kernel checks definitional equality with the corresponding
slice before the block proofs use the cached bytes.
The full prologue then checked under the same limit.

## Entry layouts

These offsets and registers describe the pinned executables. We inspected
DWARF formal parameter locations at entry and the linked loads and stores.
For example, use `llvm-dwarfdump --show-children --name=VerifyScript` on
`"$cache/core28/x86_64/bitcoind.dbg"`. On the Go binaries the full name for
the constructor is `github.com/btcsuite/btcd/txscript/v2.NewEngine`.
Entry layouts guide the proof. For each entry we still need to show the
representation covers the full input domain.

| Call | RV64 | x86-64 |
| --- | --- | --- |
| btcd finality | x10 wrapper, x11 height, x12–x14 Go time, spill x14 at sp+40 | RAX wrapper, EBX height, RCX/RDI/RSI Go time, spill RSI at RSP+40 |
| btcd Next or Execute | x10 receiver | RAX receiver |
| btcd ScriptHasOpSuccess | x10–x12 script slice | RAX/RBX/RCX script slice |
| btcd NewEngine | x10–x12 script slice, x13 tx, x14 index, x15 flags, x16/x17 caches, x8 amount, x9/x18 fetcher | RAX/RBX/RCX script slice, RDI tx, RSI index, R8 flags, R9/R10 caches, R11 amount, fetcher at entry RSP+8 and +16 |
| Core IsFinalTx | a0 tx, a1 height, a2 time | RDI tx, ESI height, RDX time |
| Core GetScriptOp | a0 iterator reference, a1 end, a2 opcode output, a3 optional data output | RDI, RSI, RDX, RCX in that order |
| Core GetSigOpCount(bool) | a0 script, a1 accurate | RDI script, RSI accurate |
| Core operator new | a0 byte count | RDI byte count |
| Core sized delete | a0 buffer, a1 capacity | RDI buffer, RSI capacity |
| Core VerifyScript | a0–a5 scriptSig, scriptPubKey, witness, flags, checker, error output | RDI, RSI, RDX, RCX, R8, R9 in that order |

* The Go wrapper points at the wire message at offset 0. The input slice
  starts at +8, its length is at +16 and lock time at +56. Each eight-byte
  slot points at a TxIn with its sequence at +88. The finality proof observes
  the full Boolean word in x10. The tokenizer's 88 bytes contain the script
  slice at +0, version +24, byte offset +28, opcode position +32, opcode
  pointer +40, payload slice +48 and two error words at +72.
* The fork uses 32-byte opcode records with a signed length at +24.
  The release uses 40-byte records. The fork's success table is 256 bytes.
  The loader zero-fills `opcodeArrayRef`. A live call needs the initialized
  pointer and stable table contents. The file hash alone cannot prove either.
  [TokenizerImages](../../BtcLean/Impl/ISA/TokenizerImages.lean) retains
  all 32 bytes of every fork record, packed little-endian. Given the live
  mapping and the pointer set by [txscript.init](https://github.com/Roasbeef/btcd/blob/4024e5693afc1284a35e3e4107b7e490ab2a666c/txscript/tokenizer.go#L11-L16),
  [TokenizerTables](../../BtcLean/Impl/ISA/TokenizerTables.lean) proves
  the opcode byte, signed framing word and BIP342 flag for every byte on
  each architecture. The generator copies the data. Lean extracts the
  fields, proves the eight-byte load and checks the independent rules.
* Core uses a contiguous input vector with begin and end at +0 and +8,
  stride 104, sequence +72 and lock time at transaction offset +52.
  The [prevector](https://github.com/bitcoin/bitcoin/blob/v28.0/src/prevector.h)
  backing a CScript has its size word at +28. Up to 28 bytes live inline.
  In the indirect case the first word is a pointer and the size encodes
  the payload length plus 29.
* btcd is fixed-address ET_EXEC. Core is ET_DYN. Add the loader bias to
  its link addresses and account for relocations before using live data.
  Core RV64 finality reads a guard through the GOT and returns via C.JR.
  Core x86-64 reads the guard through FS at offset 40. Both need stable
  guard values and stack ownership. Both proofs exclude the stack
  failure edge under the conditions below.

## Which framework to reuse

[The binary proof issue](https://github.com/Roasbeef/btclean/issues/7) and
[the framework comparison](https://github.com/Roasbeef/btclean/issues/55)
motivate the same test. Can a proof start from the linked bytes and follow
a complete loop without writing down one instruction at a time?

Use the Sail model shipped with MachCSL to check RV64 and the local
[block rule](../../BtcLean/Impl/ISA/RV64/Block.lean) to generate finite
execution proofs. For x86-64 we need a byte decoder in Lean before reusing
assembly-level reasoning. Neither x86 front end establishes byte boundaries.
The [local Lean decoder](../../BtcLean/Impl/ISA/X86/Decode.lean) now covers
all 76 instructions including the forms these front ends rejected. It also
checks each jump target and rejects a test jump into the middle of a MOV.

| Candidate | btcd finality | Core finality | Measured scope and limitation |
| --- | ---: | ---: | --- |
| [MachCSL](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408) | 50/50 | 41/41 | Kernel checks of its Sail decoder. The free monad exposes configuration reads and compressed expansion. We did not port the Iris proof stack. |
| [Ship Your Interpreter](https://github.com/BasisResearch/ship-your-interpreter/tree/fb07094cff916318c34b07494a7d739f1e53989b) | 50/50 | 41/41 | Executed the Sail decoder. Kernel reduction on the concrete register map got stuck. The symbolic executor's four-byte pins and PC advance need changes for compressed code. |
| [Kraken](https://github.com/AeneasVerif/kraken/tree/20c0659c277f62439d9f5f1573894038138bdf46) | 40/41 | 31/35 | Per-instruction AT&T elaboration rejected BTQ, ENDBR64, NOPL and both FS guard accesses. |
| [x86lean](https://github.com/jyh/x86lean/tree/ed3a24fe13053bbaf331d5bd4932071a38a16654) | 40/41 | 34/35 | Translation rejected BTQ in btcd and ENDBR64 in Core. The front end gets instruction lengths from external disassembly. |

Place clean checkouts at the linked revisions in `"$cache/candidates"` under
the names below. Install the indicated Lean versions with elan. The first
three commands build the measured components. The comparison requires Python 3
and llvm-objdump. The x86 probe uses disassembly only to measure syntax
coverage. Unsupported instructions count as failures.

```sh
d="$cache/candidates"
(cd "$d/mach/model/Lean_RV64D" && lake +leanprover/lean4:v4.32.2 build LeanRV64D)
(cd "$d/ship/riscv-lean/Lean_RV64D_executable" && lake +leanprover/lean4:v4.34.1 build LeanRV64DExecutable)
(cd "$d/kraken" && lake +leanprover/lean4:nightly-2026-09-21 build att2intel)
git -C "$d/x86lean" rev-parse HEAD
python3 -B Verification/ISA/compare.py "$cache"
bash Verification/ISA/sail.sh "$d/mach"
```

The three model or parser builds took 151, 99 and 16 seconds respectively
with four Lean threads on the test host. Warm probes took 1.55 s for MachCSL,
1.03 s for Ship and 1.04 s for Kraken, including Lean startup. x86lean spent
under 1 ms translating each listing after disassembly. The probes do different
work. These numbers describe replay cost on one host.

The Sail replay builds [the full axiom audit](../../Tests/AxiomAudit.lean)
first. Each Sail file imports the [same check](../../Tests/AxiomCommand.lean)
through the decoder and loads the proof modules it uses. This keeps
unrelated proof environments out of the per-file memory budget.

[sail.sh](sail.sh) extracts a fresh archive of the pinned model. It qualifies
Sail's `assert` under Lean 4.34 and gives a dependent choice an explicit Nat
type. [SailCheck.lean](SailCheck.lean) checks fourteen RV64 instruction streams
against Sail in the kernel under the user-mode register configuration from
MachCSL. A failed decode, unhandled effect or operand mismatch fails the proof.
The two finality functions contribute 91 instructions. The fork adds 52
in `ScriptHasOpSuccess`, 336 in `Next` and eight in four linker trampolines.
Core adds 185 instructions in `GetScriptOp` and 86 in `GetSigOpCount`.
The two write-barrier stubs, the reservation routine and the flush
wrapper add 77 instructions. The checks cover 835 decodes, including
366 compressed instructions. Separate checks cover the five instructions
on the initialized guard path, three in the resolved memset stub and two
word shifts in the Script number serializer. The Sail effects proof covers
all three immediate word shifts for arbitrary input registers. They use
five shift bits and sign-extend the 32-bit result.

[output_count_agrees](SailCheck.lean) checks all fifteen instructions
from the ordinary output selector through the CompactSize call. At
offset 1106 in SignatureHash, MULW multiplies the shifted byte count
by the inverse of five. For arbitrary register contents, the signed
word product in Sail and the low 32 bits of the local product agree
after sign extension.

The [acquire decoder](SailAcquireDecode.lean) checks all 1,024 source
and destination pairs against Sail. At opcode 0x2f the local decoder
accepts only LR.D.AQ. The ordinary replay gate still rejects this form.
On its non-reservable platform, Sail raises a load access fault even
for an aligned address. In the separate reservable profile,
[acquire_agrees](SailCheck.lean) checks the acquire read on one hart
with the same memory snapshot, protection entries and physical bounds.
`writer_load` specializes it to the four linked bytes at DoubleHashRaw
+108. The pinned Sail model's reservation hook returns unit without
changing state. There is no store-conditional or multi-hart claim.

The interpreter adds 34 more instructions from offsets 342 to 372,
432 to 460 and 1322 to 1362, each excluding the endpoint. Sail expands
the compressed AND immediate and checks the arithmetic register shift
against the low six bits of the shift count for arbitrary registers.
These are local instruction checks. Full interpreter traces still
need a proof that execution stays at checked boundaries.

[Window](../../BtcLean/Impl/ISA/RV64/Window.lean)
proves that checking the next four available bytes from a list cursor gives
the same decode as indexing the complete array. The two decoders still
determine instruction width independently.

On each trampoline `JumpAgrees` checks the effects of both instructions.
It runs Sail on the actual words with the current PC and fallthrough
address. The incoming x31 is unknown. A read before its first write,
a write to any register other than x31 or nextPC, a memory event or
a failed retirement rejects the check. Both steps of the local machine
agree with Sail on the PC, memory and all registers for any incoming
register file and mapped image.

For all fourteen symbols, `register_step` relates a step from mapped bytes
to Sail's execution of the instruction at the same linear boundary. Sail
reads the current PC, the original fallthrough PC and the incoming integer
registers. The proof compares the entire resulting state, including the
destination register and the successor PC. It requires a halfword-aligned
successor. A compressed instruction keeps its two-byte fallthrough when
Sail expands it. The kernel counts 495 register or control instructions.
The `register_effects` proof disables memory requests. `enable_ram`
shows that the same result holds with the RAM service enabled as used
by `register_step`.

The other 340 instructions access data memory. `checked_step` covers
all 835 instructions. At a boundary it requires an executable mapping,
an allowed local data access and aligned PCs. Sail computes the effective
address, checks protection and physical memory attributes, and requests
the load or store. A plain RAM request reads or writes the local byte
memory in little-endian order. The proof compares the exact PC, register
file and memory after retirement, including sign extension, truncation
and every unchanged byte.

`UserRAM` restricts permitted data bytes to the low 56 address bits
outside the interrupt controller at [0x02000000, 0x020c0000). The
platform uses user mode with translation disabled, one physical RAM
region and a matching NAPOT protection entry. The kernel also checks
that Sail retains the programmed address and permissions. Accesses must be
naturally aligned. The proof uses the local mapped-byte fetch and checks
Sail's decode and execution. Linux page tables and hardware fetch
faults stay outside this model.

[SailFinality.lean](SailFinality.lean) checks complete calls to RV64
finality in both btcd layouts and Core. `paired_both_layouts` and
`paired_isFinalTx` give a finite trace from the entry PC through the
retired return. Each step preserves the image and agrees with Sail
on the entire resulting state under the same `UserRAM` restriction.

For these functions we limit the executable region to the linked
symbol and check every halfword offset where the local decoder can
succeed. That includes the upper halves of 32-bit instructions. At two
such offsets in the Go image, 6 and 34, the local decoder retains the
immediate in a C.NOP hint. The local interpreter discards the write
to x0. Sail retires the hint directly. The kernel proves equal
effects in both cases. The original linear check still
requires exact agreement on all operations and widths.

[SailTrace](SailTrace.lean) applies the same check to each
halfword in a mapped region and pairs the finite trace through
the return instruction. [SailScript](SailScript.lean) uses it
for the following RV64 returns under the same `UserRAM` condition.

* `paired_getScriptOp` and `paired_withRoom` cover the Core reader
  with a null output pointer or sufficient existing vector capacity.
* `paired_stopped` and `paired_of_read` cover an already stopped
  btcd tokenizer and a successful token read, including direct
  pushes and all three length prefixes. Offsets 230 and 482 in
  Next are upper halfwords. The all-offset check also proves XORI
  agrees with Sail there.

The [checked RV64 scanner](../../BtcLean/Impl/ISA/RV64/ScanChecked.lean)
proves `ScriptHasOpSuccess` with access checks whenever the independent
scanner finds an OP_SUCCESS or reaches the end. With the barrier
disabled these paths require no runtime calls. An incomplete push
before a hit takes the error path, which needs separate contracts.
Replay with `lake build BtcLean.Impl.ISA.RV64.ScanChecked`.

[Scan.returns_malformed](../../BtcLean/Impl/ISA/RV64/ScanRejected.lean)
and [Parse.returns_malformed_at](../../BtcLean/Impl/ISA/RV64/ParseRejected.lean)
bind a failed read to the tokenizer at its actual cursor. For
`[1, 2, 2]` the first push consumes the middle byte and the
truncated push starts at offset two. The scanner returns false
and the parser returns a boxed error. Both paths require the two
Go error helper contracts and a disabled write barrier.
Replay with `lake build BtcLean.Impl.ISA.RV64.ScanRejected BtcLean.Impl.ISA.RV64.ParseRejected`.

On x86-64 the [scanner](../../BtcLean/Impl/ISA/X86/ScanChecked.lean)
checks the return address pushed by each CALL as well as the two
frames. OP_SUCCESS can return before a truncated push. A push that
the scanner actually [reaches](../../BtcLean/Impl/ISA/X86/ScanRejected.lean)
and cannot read produces zero after the two Go error calls. The
[parser](../../BtcLean/Impl/ISA/X86/ParseRejected.lean) exposes the
same live cursor and returns the boxed error. Both results assume
the stated memory layout and permissions, a disabled barrier and
the specified runtime responses on failure.
Replay with `lake build BtcLean.Impl.ISA.X86.ScanRejected BtcLean.Impl.ISA.X86.ParseRejected`.

[SailSigOps](SailSigOps.lean) pairs both accuracy modes of
`GetSigOpCount` and every nested reader call. The reader occupies
the 548 bytes immediately before the counter, so the relocated
counter must start at address 548 or above. The exact count
requires `20 * bytes.length < 2 ^ 31`. The ordinary RAM condition
still applies. These results do not pair allocation calls or the
complete Script entry points. Run the same `sail.sh` command above
to check all the paired returns and their axiom lists.

`paired_images` lets the checked trace cross between disjoint
linked regions. [SailScript](SailScript.lean) pairs the btcd parser
and all nested Next calls on any complete version-zero script with
a valid slice, sufficient stack, a disabled barrier and ordinary
user RAM. [SailScan](SailScan.lean) pairs scanner hits and exhaustion
on those permissions, including hits before a malformed suffix.
The effect proofs now cover SLTIU, SRL, SH, MUL and MULHU as well.
These halfword checks do not change the linear decode count.

[SailParserExample](SailParserExample.lean) proves a closed instance
from the OP_1 constructor entry. Both the nil unlocking script and
the OP_1 locking script reach the linked parser. `parserRAM` permits
reads below 32 MiB and in the seven heap windows starting at 64 MiB.
This excludes the interrupt controller from the original fixture's
readable range and preserves write and execute permissions. The
two parser runs and their nested calls retire in Sail. The caller
uses the local checked machine and the fixture's allocator responses.

On a malformed read, [SailError](SailError.lean) checks the call
and return instructions around `concatstring4` and `convT`, including
the two linker trampolines. A positive gap between executable
images suffices because any fetch crossing that gap would lack
permission for at least one byte. The two runtime responses remain
explicit. [SailScanError](SailScanError.lean) and
[SailParseError](SailParseError.lean) keep the actual tokenizer
cursor and return the scanner's false result and the parser's
error, respectively. The same `sail.sh` run checks these results.

[SailPushOnly](SailPushOnly.lean) pairs the linked RV64
IsPushOnlyScript return with Sail for every represented script
under the scanner's stack, table and ordinary user RAM conditions
with the write barrier off. A non-push stops the scan even if the
remaining bytes contain a malformed push. When the scan reaches a
failed read, the proof retains the actual cursor and opcode and
pairs the instructions before, between and after the two modeled
Go responses. Both paths return the independent push-only verdict
and restore the caller's links. The helper code is mapped and
protected. Its effects still come from the runtime contracts.

[SailExecute](SailExecute.lean) checks the btcd RV64 push loop with
an empty scriptSig and witness verification off. The constructor
returns an engine after four explicit allocation responses.
From Execute entry through the final dispatch return at Step+214,
Sail agrees at every instruction on the path for one to 1,000
nonempty pushes. [SailExecuteLimit](SailExecuteLimit.lean) pairs
the same path to depth 1,000 and the next push to depth 1,001.
These two intermediate results stop before the final depth branch.

[SailExecuteConstructor](SailExecuteConstructor.lean) checks the
instructions before, between and after the four allocations.
[paired_executeSpend](SailExecuteReturn.lean) connects the same
engine to the public Execute call, the depth test and the Boolean
pop. Both outcomes pass through the DropN conversion. A false
item needs another conversion for the error returned to the caller.
[paired_executePushOverLimit](SailExecuteOverLimit.lean) instead
follows the depth error and its conversion without popping the top.
These results pair the linked client instructions with Sail under
the stated entry and ordinary RAM conditions. The allocator and
conversion responses are explicit contracts.

[SailExecuteText](SailExecuteText.lean) checks the twelve symbols
as eleven disjoint intervals. Execute and its adjacent loop share
one interval. [SailExecuteExample](SailExecuteExample.lean) uses
the same five locking bytes and replies as the four-way example.
It restricts readable addresses to ordinary user RAM. The two
slots point to `0x1001` and `0x1004` with lengths one and
capacities four and one. The
[concrete return](SailExecuteReturnExample.lean) reaches `0x5000`
with both error words zero and one item left. The same `sail.sh`
command above checks these proofs and their
[dependencies](SailExecuteAudit.lean).

[SequenceFixture.agree_of_weight](SailExecuteSequence.lean)
uses [the same RAM restriction](SailExecuteSequenceRAM.lean)
for any selected transaction input in a block within the weight
limit. With flags clear, an empty scriptSig and a locking
script of at most 10,000 bytes, the last of 1–1,000 nonempty
pushes decides the result. At 1,001 the same constructor state
leads to the depth error. Both branches derive the paired run
from the spend using the modeled allocation and conversion
replies. The audit follows both branches to the paired
instruction steps and checks the transaction size bound.

For the [first empty push](SailVerifyZeroFirst.lean), Sail follows
EvalScript from entry through the first [reader return](SailVerifyZeroReader.lean)
at offset 400. The script cursor advances by 1, 2, 3 or 5 bytes.
The three pointers of the temporary data vector stay null.

A truncated first push takes a different path. The [page-sized
caller](SailVerifyTruncated.lean) reserves 3,840 bytes. A [separate
allocation](SailVerifyFullTruncated.lean) raises that limit to 10,000.
The RV64 Core result used in the four-way agreement is the final
state of the paired trace through RET. The only service transitions
are the two [resolved fills](SailVerifyTruncatedFills.lean) at stack
offsets 217 and 258. The proof assumes ordinary user RAM and the
specified fill responses. The [boundary checks](SailVerifyFullBoundary.lean)
use three-input transactions whose third input is 3,841 or 10,000
bytes long. Each declares one more payload byte than it contains.

The [joint theorem](SailVerifySequenceJoint.lean) derives
all four linked returns and both RV64 Sail paths from the
same selection and weight bound under these zero flags.
[Core's fetch permissions](SailVerifySequenceText.lean)
cover all thirty images. For the large verifier and interpreter
symbols, [halfword_join](SailTrace.lean) joins checks on
successive ranges. Each range can inspect a four-byte
instruction across its boundary. The last range must account
for the end of the image.

The loader locates each image by linked address and checks its bytes.
Some images are adjacent, including the signature encoding check and
the signature helper. [ClosedImages](SailTrace.lean) requires either
an inaccessible byte at the end or an even size with a two-byte fetch
at the last halfword. In both cases the whole instruction belongs to
one image. The Go paths still use the gap between their images.

[Core's path](SailVerifySequence.lean) pairs each instruction
through the [interpreter loop](SailVerifySequenceLoop.lean)
and [return](SailVerifySequenceReturn.lean).
The [responder](SailVerifySequenceReply.lean) supplies zero
fill, byte copying, allocation and sized delete at their call
boundaries. The [dependency audit](SailVerifySequenceAudit.lean)
checks the interpreter and paired returns. Use the same
`sail.sh` command above to replay the joint result.

With one nonempty push per script, the [two-script theorem](SailVerifySplitJoint.lean)
uses the same selected input and spent coin for all four returns
and both RV64 Sail paths. Each payload has 1 to 520 bytes. With
flags clear, the locking item decides even if the unlocking item
has the opposite truth value.

[btcd](SailExecuteSplit.lean) pairs the constructor and execution
through the script switch. [Core](SailVerifySplit.lean) pairs the
two interpreter calls, including growth of the stack from one slot
to two, and the final verifier return. The paths keep allocation,
copying and other runtime calls explicit. The same `sail.sh` command
checks the [btcd](SailExecuteSplitAudit.lean) and [joint](SailVerifySplitAudit.lean)
dependencies.

### A nonempty unlocking push followed by OP_DUP

[The joint theorem](SailVerifyDupJoint.lean) takes one selected
transaction input and the spent coin at that index. Its scriptSig
pushes 1 to 520 bytes, its scriptPubKey is `0x76`, and all flags
are clear. The block weight bound supplies the input count bound
for the Go layouts. All four linked returns agree with the truth
of the original bytes.

The [btcd path](SailExecuteDup.lean) copies the slice header.
The [Core path](SailVerifyDup.lean) allocates a temporary, grows
the one-slot array and gives the duplicate its own buffer. The
paired paths agree with the checked machine states at the actual
returns, including the verifier's return after stack destruction.
Both use explicit runtime replies. The same `sail.sh` command
checks the [btcd](SailExecuteDupAudit.lean) and
[joint](SailVerifyDupAudit.lean) dependencies.

### The paired btcd P2PKH caller on RV64

[KeyFixture.selected_of_weight](SailExecuteKeySpend.lean) takes a
selected transaction input with two positive pushes and a spent
coin at that index with the 25-byte P2PKH program. The weight
bound supplies the limits for the transaction in verifier memory.
The [paired caller](SailExecuteKeyPaired.lean) runs the constructor,
both pushes, the script switch, OP_DUP and the next dispatch. The
four allocations and error conversion retain their checked runtime
contracts. Each intervening client instruction also retires in Sail
under the ordinary RAM policy.

The [same checked state](SailExecuteKeyClient.lean) enters OP_HASH160
with the dispatch link, opcode index one and two charged operations.
It retains the complete transaction, both scripts, the signature and
both references to the key. The [two examples](SailExecuteKeyExamples.lean)
reach this state with different signatures. These proofs stop before
the first handler instruction. The same `sail.sh` command checks
the [dependencies](SailExecuteKeyAudit.lean).

[The paired handler](SailExecuteKeyHashPair.lean) pops the
duplicate through nipN and saves its actual slice header. The
[type descriptors](SailExecuteKeyHashSource.lean) identify an
array of twenty bytes at the reached allocation request. The
[allocator response](SailExecuteKeyHashGrant.lean) zeroes the
fresh object and [preserves the pinned images](SailLoadedKeep.lean).
The service contract is unchanged.

At [Hash160 entry](SailExecuteKeyHashSpend.lean), the original
transaction and two lower stack slots are intact. The argument
registers name the second push. The [two examples](SailExecuteKeyHashExamples.lean)
read the same 65-byte key at `0xc049` and different signature
bytes at `0xc046`. The claim ends before execution of Hash160.
The [dependency check](SailExecuteKeyHashAudit.lean) runs under
the same `sail.sh` command.

[The Hash160 caller and its trampoline](SailExecuteKeyShaCall.lean)
reach SHA-256 with the original key. The existing SHA-256 service
admits [a concrete response for each scratch choice](SailExecuteKeyShaReply.lean).
Every allowed response supplies the [32-byte copy](SailExecuteKeyShaCopy.lean)
used by the linked RIPEMD-160 wrapper. Both this copy and the
[receiver initialization](SailExecuteKeyShaWrite.lean) stay inside
their respective [certified images](SailOneImage.lean).

[The selected spend](SailExecuteKeyShaThrough.lean) reaches Write
with a fresh receiver. [Two examples](SailExecuteKeyShaExamples.lean)
read the same 65-byte key at the SHA-256 request and the SHA-256
of that measured key at Write. The [audit](SailExecuteKeyShaAudit.lean)
follows the paired caller through that request. SHA-256 remains a
service and no RIPEMD-160 response has occurred.

[The paired RIPEMD-160 continuation](SailExecuteKeyRipemdThrough.lean)
uses the existing Write and Sum services with independent scratch.
The [linked Sum call](SailExecuteKeyRipemdSum.lean) uses the same
buffered SHA-256 bytes and a fresh 20-byte destination. After its
response, [both wrappers](SailExecuteKeyRipemdReturn.lean) return
the digest to the opcode handler. [Publication](SailExecuteKeyRipemdPlace.lean)
places those bytes in the original allocation. The handler,
dispatcher and executeOpcode [return](SailExecuteKeyRipemdLeave.lean)
to Step +214 with nil error.

[The reached engine](SailExecuteKeyRipemdStep.lean) retains the
selected transaction, both unlocking items and the new third
slot. The [witness](SailExecuteKeyRipemdWitness.lean) follows the
observed pointer and length of that slot for each assignment of
the three scratch memories. The [general proof and two examples](SailExecuteKeyRipemdExamples.lean)
stop before the locking commitment push. Equality and signature
verification are outside this [dependency check](SailExecuteKeyRipemdAudit.lean).

[The commitment push](SailExecuteKeyLiteralPush.lean) resumes
the paired interpreter after HASH160. [Both Step returns](SailExecuteKeyLiteralAdvance.lean)
advance the ordinal without disturbing the transaction or stack.
The [paired dispatch](SailExecuteKeyLiteralDispatch.lean) reaches
OP_EQUALVERIFY with a charge of three and four live items.

[The operand readback](SailExecuteKeyLiteralView.lean) follows
the third and fourth pointers from the actual stack. The digest
has length and capacity twenty. The commitment has length twenty
and capacity twenty-two, including two more script bytes.
[Every admitted response](SailExecuteKeyLiteralThrough.lean)
reaches those operands. The [signed input](SailExecuteKeyLiteralExamples.lean)
uses both its original coin and a coin with one changed commitment
byte. The [dependency check](SailExecuteKeyLiteralAudit.lean)
stops at handler entry before the comparison.

[The paired memory comparison](SailExecuteKeyCompareThrough.lean)
uses the two handler images, nipN, the trampoline and the linked
comparison routine. The [fetch proof](SailExecuteKeyCompareText.lean)
checks the final halfword where two opcode images meet. Both pops
return the original slices, [first the commitment](SailExecuteKeyCompareFirst.lean)
and [then the computed digest](SailExecuteKeyCompareSecond.lean).
The [call and return](SailExecuteKeyCompareResult.lean) execute
the comparison loop over twenty bytes.

[The register readback](SailExecuteKeyCompareView.lean) follows
x10 and x11 at the call. [The signed example](SailExecuteKeyCompareExamples.lean)
returns one in x10 at opcodeEqual +108. Changing one commitment
byte yields zero at the same site, for every choice of hash
scratch. [The dependency check](SailExecuteKeyCompareAudit.lean)
stops before publishing the result on the script stack.

[The paired Boolean return](SailExecuteKeyBooleanThrough.lean)
uses the comparison bit to choose a nil slice or the [checked
single-byte allocation](SailExecuteKeyBooleanGrant.lean).
The [stack write](SailExecuteKeyBooleanStore.lean) and
[PopBool](SailExecuteKeyBooleanPop.lean) share the measured
header and payload. At abstractVerify +54, x10 contains the bit,
x11 and x12 are zero, and both original unlocking items remain.

[The signed examples](SailExecuteKeyBooleanExamples.lean) give
one for the original commitment and zero for the changed byte.
Each hash scratch assignment has a [connected witness](SailExecuteKeyBooleanWitness.lean).
The [dependency check](SailExecuteKeyBooleanAudit.lean) stops
before the success and error exits from abstractVerify.

[The paired equality check](SailExecuteKeyVerifyThrough.lean)
returns to Step +214. A match leaves a nil error. A mismatch uses
the [two measured string arguments](SailExecuteKeyVerifyConcat.lean)
and the [typed error copy](SailExecuteKeyVerifyCopy.lean).
Each call has a [response](SailExecuteKeyVerifyReplies.lean), and
the conclusion holds for every admitted response.

[The mismatch proof](SailExecuteKeyVerifyPublic.lean) follows the
actual Step, loop and Execute returns to the public caller. The
[returned state](SailExecuteKeyVerifyRun.lean) preserves the selected
transaction and the two original pushes. Its nonnil error agrees
with the independent Script rejection under clear flags.

[The agreement theorem](SailExecuteKeyVerifyAgreement.lean)
compares this transaction layout with the earlier checked caller
that installs only the scripts. The [readback](SailExecuteKeyVerifyReadback.lean)
uses each returned x11 to read code 21 and the pointer and length
of `OP_EQUALVERIFY failed`. Both callers agree on these fields, the
message, PC, SP, thread, error table and verdict. The
[two examples](SailExecuteKeyVerifyExamples.lean) change just the
first commitment byte on the signed and invalid payments. The
[audit](SailExecuteKeyVerifyAudit.lean) checks that the paired
rejection is independent of the earlier rejection theorem.
The matching path still needs its CHECKSIG continuation.

On a match, the [paired return to Step](SailExecuteKeyCheckReady.lean)
leaves the cursor at 24. The [last locking byte](SailExecuteKeyCheckDispatch.lean)
dispatches CHECKSIG with return link +2760. The charge is four
and the stack depth is two. [Reading both slices](SailExecuteKeyCheckView.lean)
through the engine's stack pointer recovers the selected
signature and public key, in that order.

[The weighted entry proof](SailExecuteKeyCheckThrough.lean)
uses the same transaction and the original two pushes. The
[signed and invalid inputs](SailExecuteKeyCheckExamples.lean)
both have [connected paths](SailExecuteKeyCheckWitness.lean)
for every earlier scratch assignment. The
[audit](SailExecuteKeyCheckAudit.lean) stops before CHECKSIG
pops either operand or verifies the signature.

The [CHECKSIG image](SailExecuteKeyOperandText.lean) has
1,289 halfword starts. The fetch proof checks 256 starts at a
time, keeping the following bytes available for instructions
across a boundary. Both [stack calls](SailExecuteKeyOperandPop.lean)
use the same certified nipN image. The key returns to +72, then
the signature to +94. The stack is empty after the second return.

The [legacy branch](SailExecuteKeyOperandLegacy.lean) reads the
engine fields and clears two verifier objects before the
[constructor call](SailExecuteKeyOperandCall.lean). The paired
[argument readback](SailExecuteKeyOperandView.lean) reads the
key through x10 and x11, the signature through x13 and x14,
and the selected transaction through x16. The
[weighted proof](SailExecuteKeyOperandThrough.lean) and
[two examples](SailExecuteKeyOperandExamples.lean) cover all
earlier scratch assignments. The
[audit](SailExecuteKeyOperandAudit.lean) follows these arguments
to the +1728 link, before verifier construction.

The [paired parser calls](SailExecuteKeyParseCalls.lean)
follow the verifier through both prologues to the routine that
[reads the method byte](SailExecuteKeyParseEncoding.lean).
Clear flags yield two nil [encoding returns](SailExecuteKeyParsePolicy.lean)
at +222 and +238. At the public-key parser the
[measured arguments](SailExecuteKeyParseView.lean) supply the full
key in x10 and x11. The parser frame retains the signature pointer,
shortened length, method word and original engine. The
[weighted proof](SailExecuteKeyParseThrough.lean) and
[audit](SailExecuteKeyParseAudit.lean) connect these reads to the
same selected transaction and caller under every earlier response.
[Four inputs](SailExecuteKeyParseExamples.lean) include a method
byte alone and a key that fails SEC1 parsing. These checks stop
at the key request with return link +252, before the service replies.

The [key response](SailExecuteKeyReplyBranch.lean) uses the
measured SEC1 bytes. A failed key sends the paired client to
+320. Otherwise the client reloads the shortened signature
and the [second service](SailExecuteKeyReplySplit.lean) returns
to +270. Both [service choices](SailExecuteKeyReplyResume.lean)
use the original response functions and independent scratch.
The [linked RET](SailExecuteKeyReplyReturn.lean) reaches +134,
where the caller still has the original key, full signature
and selected transaction. The
[returned words](SailExecuteKeyReplyWords.lean) distinguish
the actual signing method from the parser error interface.

The [weighted proof](SailExecuteKeyReplyThrough.lean) and
[response witnesses](SailExecuteKeyReplyWitness.lean) keep
both parser branches. [Four inputs](SailExecuteKeyReplyExamples.lean)
exercise the identical successful parsing of two full signatures
and the two different exits for a failed key and an empty prefix.
The [audit](SailExecuteKeyReplyAudit.lean) checks the paired
client through +134. SEC1 and signature parsing remain services.
This return precedes signing and ECDSA verification.

The paired [parser branch](SailExecuteKeyBuildSelect.lean)
uses that error tag. Both arms clear the record. Only a successful
parse [fills it](SailExecuteKeyBuildRecord.lean). The enclosing
[constructor](SailExecuteKeyBuildReturn.lean) clears 288 bytes
and on success publishes the tag, engine and
[four slices](SailExecuteKeyBuildPayload.lean). These hold the
original signature, shortened signature, key and locking script.

At CHECKSIG +1728 the [weighted result](SailExecuteKeyBuildThrough.lean)
keeps both saved links and the original transaction. The
[handler view](SailExecuteKeyBuildView.lean) distinguishes those
live fields from the error pair and cleared object. Either
parser failure precludes ECDSA acceptance for any digest. The
[witness](SailExecuteKeyBuildWitness.lean) keeps all seven scratch
choices. The [four inputs](SailExecuteKeyBuildExamples.lean) and
[audit](SailExecuteKeyBuildAudit.lean) stop at that same return.
A successful parse leaves the ECDSA verdict open.

The paired [CHECKSIG handler](SailExecuteKeyRouteCopy.lean)
copies the 36 words twice and tests the original error
interface. With a nil tag it calls the verifier with link
+2048. The [receiver](SailExecuteKeyRouteReceiver.lean) at x10
holds the original engine, four measured slices and method.
A non-nil tag [saves both error words](SailExecuteKeyRouteView.lean)
and reaches the 24-byte allocation request with link +1996.

The [weighted proof](SailExecuteKeyRouteThrough.lean) and
[witness](SailExecuteKeyRouteWitness.lean) use the same seven
scratch choices. The [examples](SailExecuteKeyRouteExamples.lean)
and [audit](SailExecuteKeyRouteAudit.lean) check both call sites
and arguments. Neither call has returned at this point.

On either failed parse the [classifier call](SailExecuteKeyIssueCall.lean)
uses the typed allocation and the original saved error pair.
The two pinned types differ. The [returned zero](SailExecuteKeyIssueSkip.lean)
takes CHECKSIG to its result test at +2054 with the original engine,
signature length and dispatcher link. Both service contracts keep
their [actual response functions](SailExecuteKeyIssueReplies.lean).

The [paired proof](SailExecuteKeyIssueThrough.lean) retains
the verifier entry on success. On failure the
[witness](SailExecuteKeyIssueWitness.lean) carries all nine scratch
choices. The [agreement theorem](SailExecuteKeyIssueAgreement.lean)
compares the measured zero at the result test with the independent
clear-flags Script rejection on ordered coins. The
[examples](SailExecuteKeyIssueExamples.lean) and
[audit](SailExecuteKeyIssueAudit.lean) cover a failed key and
a method-only signature. The handler still has to publish the
Boolean and return to the dispatcher.

## Core finality

Run `lake build BtcLean.Impl.ISA.RV64.CoreFinality BtcLean.Impl.ISA.X86.CoreFinality`.
Both [return proofs](../../BtcLean/Impl/ISA/README.md#bitcoin-core-finality-on-both-architectures)
start at the symbol address plus a loader bias. The input vector has
one 104-byte element per transaction input and a nonwrapping end
pointer. The signed height and time arguments represent the chosen
Lean context. RV64 takes a sign-extended 32-bit height and an even
return address. x86-64 reads the low 32 bits of RSI.

The RV64 prologue reads the pointer at entry plus `0x9d62b2` and
copies the guard it addresses. The proof allows any resolved pointer
whose guard bytes lie outside the 32-byte frame. x86-64 copies the
guard from FS+40 outside its 24-byte frame. In both proofs the frame
misses the code and the transaction fields. The instructions reload
the same guard and bypass the call to `__stack_chk_fail`.

Each module proves `checked_isFinalTx` alongside the original return
theorem. The [transaction permissions](../../BtcLean/Impl/ISA/CoreAccess.lean)
cover the four-byte lock time, the vector endpoints and the sequence
word at offset 72 of each 104-byte element. RV64 also needs permission
to read the relocated pointer and guard, and to store and reload both
the guard copy and saved link. On x86-64 the guard slot and caller
stack word must be readable, the guard copy readable and writable,
and the saved return PC canonical in the low half. Each proof checks
fetches in the relocated executable mapping. The caller still supplies
the loader state. Full Sail effect agreement remains open.

## Discriminating controls

[negative.py](negative.py) runs the normal binding checks first. It puts a
copy of each ELF in a temporary directory, changes one branch and reads
the symbol back. [FinalityControl.lean](FinalityControl.lean) executes a call
with lock time 1, height 1 and one input with sequence 0. Equality must fail
the strict cutoff. All four calls must return to the saved address.
The Core controls use a nonzero load bias and a nonzero guard.

| Target | Offset | Original bytes | Replacement | Before | After |
| --- | ---: | --- | --- | ---: | ---: |
| btcd RV64 | 92 | `63 49 73 00` | `63 d9 63 00` | 0 | 1 |
| btcd x86-64 | 77 | `7f 0c` | `7d 0c` | 0 | 1 |
| Core RV64 | 52 | `63 c0 c8 02` | `63 50 16 03` | 0 | 1 |
| Core x86-64 | 52 | `7c 23` | `7e 23` | 0 | 1 |

The harness binds the original symbol to a local definition and rechecks the
proof. It repeats that step with the modified symbol, keeping every proof
term fixed. The first failure must be the unresolved branch immediately
after the strict comparison. An early decode or import failure fails the test.
The concrete executions are diagnostic checks. The universal results are
the Lean theorems over the original bytes.

## Proof cost and remaining work

With warm dependencies, `/usr/bin/time -p lake env lean` took 4.14 s on
[Btcd/RiscV/Proof.lean](../../BtcLean/Impl/Btcd/RiscV/Proof.lean) and
3.36 s on the first [RV64 block proof](../../BtcLean/Impl/ISA/RV64/Finality.lean).
With `checked_both_layouts` the same module took 3.43 s. Counting every
line, including comments and whitespace, gives 303/50 = 6.06 lines per
instruction before, 242/50 = 4.84 for the first block proof and
297/50 = 5.94 including both permission-checked calls. One proof
covers both layouts in 17 block invocations. Fetch, Block, Path and
Tactic now add 527 reusable RV64 lines including compressed returns
and permission checks for intermediate states.
BlockTactic and Need add 75 and 37 lines shared with x86-64.
BlockWindow adds 87 reusable RV64 lines for large symbols.
The finality proof uses the original full symbol rule.
FinalityDecode adds 44 lines of image checks. Access and Call add 237 lines
of separate permission rules. The generated images, Sail comparison and
existing machine are separate from this comparison. The new proof imports
the original contract and establishes it again from memory steps.

Run `lake build BtcLean.Impl.ISA.RV64.Finality` to check both layouts.
The checked proof uses the same code mapping, argument representation
and even return address. It also requires a halfword-aligned executable
symbol, natural alignment and read access for the Go fields and input
slots, and write access for the eight-byte spill at SP+40. The decoder
determines the width of each fetch. A two-byte instruction needs only
two executable bytes.

The first [x86-64 proof](../../BtcLean/Impl/ISA/X86/Finality.lean) took 3.27 s
and had 279/41 = 6.80 lines per instruction. The original x86-64 modules
add 778 lines of decoding and execution machinery and 145 lines of image
checks including the tokenizers and scanners. There was no previous
x86-64 proof to compare. The model tracks
the flag predicates used on these paths. An untracked flag read stops
execution. The model assumes long mode with CET disabled.

The same file with `checked_isLockTimeSatisfied` replayed in 3.26 s
and has 385/41 = 9.39 lines per instruction. The shared field checks
add 46 lines. [Access](../../BtcLean/Impl/ISA/X86/Access.lean) and
[CheckedBlock](../../BtcLean/Impl/ISA/X86/CheckedBlock.lean) added 330
lines at the time of the finality comparison. The original return theorem still
has the same hypotheses. Supplying a permission map checks every
instruction fetch, data access and control transfer on the same path.
Run `lake build BtcLean.Impl.ISA.X86.Finality` to check both.

The checked theorem requires executable code, a readable Go wrapper,
lock time, slice data pointer and length, every input pointer and its
sequence field, the saved caller address at RSP and an eight-byte
writable spill at RSP+40. Every accessed byte and the return target
must lie below 2⁴⁷. The input pointers may repeat. CET and alignment
checking are disabled. The model assumes ordinary mapped user memory
and SSE support. It does not derive a process's mappings from Linux.

The [fork boundary checks](../../BtcLean/Impl/ISA/X86/TokenizerDecode.lean)
cover all 185 scanner bytes and 1289 tokenizer bytes. They check every
local jump and report the 2 and 26 direct calls respectively. The scanner
calls Next at `0x79fe40`. The other target is the stack-growth stub at
`0x48e880`. The checks reject a truncated near branch, a truncated vector
store and a branch into the middle of a spill. A whole-symbol boundary
check alone says nothing about which calls a particular script reaches.

### Core tokenizer and sigop counter

The [generated images](../../BtcLean/Impl/ISA/TokenizerImages.lean)
include both `GetScriptOp` and `GetSigOpCount(bool)` from each Core
executable. Their addresses are relative to the loader bias. Replay
the full symbol checks with
`lake build BtcLean.Impl.ISA.RV64.TokenizerDecode BtcLean.Impl.ISA.X86.TokenizerDecode`.

| Core symbol | RV64 bytes | RV64 instructions | x86-64 bytes | x86-64 instructions |
| --- | ---: | ---: | ---: | ---: |
| GetScriptOp | 548 | 185 | 683 | 183 |
| GetSigOpCount(bool) | 226 | 86 | 243 | 75 |

The x86-64 counter calls the pinned tokenizer at `0x8369b0` and has
a stack failure edge. The tokenizer contains four calls. The full
linear checks cover optional data copies and the allocation branches.
They establish instruction boundaries.

For a null data output, both
[`GetOp.returns_getScriptOp` proofs](../../BtcLean/Impl/ISA/Core/README.md)
run from the relocated entry through return. The range must have fewer
than 2³¹ bytes and its end pointer must fit without wraparound. The
iterator, opcode and local frame are disjoint and separate from the
code, script and guard. RV64 uses 112 stack bytes, reads the guard
pointer through a slot at entry + 0x6b153e outside the frame and needs
an even link. On x86-64 the frame uses 88 bytes below the return word,
the guard lives at FS+40 and both output fields must avoid the return
word. Both proofs derive the guard comparison and the exact cursor,
opcode and result, including exhaustion and truncation. Neither calls
an external helper on this path.

Replay with `lake build BtcLean.Impl.ISA.RV64.GetOp BtcLean.Impl.ISA.X86.GetOp`
and `lake env lean Verification/ISA/PathAudit.lean`. The audit checks that
each return uses its corresponding reader body and checked block rules.

On RV64, [`GetOp.checked_getScriptOp`](../../BtcLean/Impl/ISA/RV64/GetOpNull.lean)
checks all fetches, reads and writes on this null-output call. It
requires executable text, readable script bytes, a readable and
writable frame and cursor, a writable opcode slot and readable guard
pointer and guard. The scalar accesses use their natural alignments.
The script itself may begin at any byte. The reader tests for a
complete length field before reading its bytes. For PUSHDATA2 and
PUSHDATA4 the reader writes them into its frame and reloads the
length at SP+18 or SP+20. The [proof of these accesses](../../BtcLean/Impl/ISA/RV64/GetOpField.lean)
also applies to the vector parser through capacity selection.
Replay with `lake build BtcLean.Impl.ISA.RV64.GetOpNull`.

On x86-64, [GetOp.checked_getScriptOp](../../BtcLean/Impl/ISA/X86/GetOpNull.lean)
checks the same null-output call from entry through RET. Its
[parser](../../BtcLean/Impl/ISA/X86/GetOpBody.lean) shares the
decoded blocks between both execution modes using
[arrivesWith_block](../../BtcLean/Impl/ISA/X86/CheckedBlock.lean).
The checked mode requires executable text, a readable suffix,
a readable and writable cursor, a writable opcode slot and
a readable guard at FS+40. The stack has 88 writable bytes and
96 readable bytes including the return address. The return target
must lie below 2⁴⁷. The code checks the available prefix before
loading each length field, including unaligned words. It needs
no allocation or external response. Replay with
`lake build BtcLean.Impl.ISA.X86.GetOpNull` and
`lake env lean Verification/ISA/PathAudit.lean`.

[GetOp.checked_withRoom](../../BtcLean/Impl/ISA/X86/GetOpVector.lean)
also checks the x86-64 reader when the caller supplies a vector with
enough capacity for `Output.payload bytes`. The reader needs the
24-byte header readable, its 8-byte finish field writable and write
permission for exactly the payload length in the existing buffer.
With those permissions and the reader's entry and separation
conditions, it reaches RET with the parsed bytes, cursor, opcode and
success bit. A malformed push clears the vector. This case requires
no allocator. Replay with `lake build BtcLean.Impl.ISA.X86.GetOpVector`.

[GetOp.returns_one](../../BtcLean/Impl/ISA/RV64/GetOpChecked.lean)
adds checked permissions for a nonempty range beginning with OP_0
or any of the 177 bytes above OP_PUSHDATA4. It accepts an omitted
data vector or three null vector pointers. The checked loads and
stores include the initial invalid marker, iterator, script byte,
optional header, published opcode, guard and saved registers. The
reader advances by one byte, returns true and agrees with `Token.read`
for any represented tail. No heap response is needed. Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpChecked`.

[X86.GetOp.returns_one](../../BtcLean/Impl/ISA/X86/GetOpChecked.lean)
checks the same 178 leading bytes on x86-64 for any represented
suffix. The 88-byte private frame holds the saved registers and TLS
canary. Reading the incoming link requires eight additional bytes.
The [body](../../BtcLean/Impl/ISA/X86/GetOpOne.lean) checks the
optional vector, writes the invalid marker, advances the iterator
and commits the opcode. OP_0 takes the zero-length copy path. Both
the checked and functional proofs use the same
[epilogue](../../BtcLean/Impl/ISA/X86/GetOp.lean).
Replay with `lake build BtcLean.Impl.ISA.X86.GetOpChecked`.

For a non-null vector, `GetOp.parseVector` starts at the store of the
invalid opcode. The reader clears the vector before testing the
iterator. Its three words are the buffer start, contents end and
allocation limit. The reader preserves the allocation. A truncated
push, exhaustion or a non-push reaches the guard with an empty vector.
A complete push reaches the capacity check, even for zero bytes.
Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpClear BtcLean.Impl.ISA.X86.GetOpClear`.

Given the cleared header, `GetOp.capacity` proves which branch the
reader takes. An empty push skips both loops. A positive length that
fits starts the reuse loop at offset 492 on RV64 or 640 on x86-64.
Otherwise the reader enters the growth path described below. Its copy
loop starts at 334 on RV64 or 432 on x86-64 after allocation.

`GetOp.copyReuse` and `GetOp.copyGrowth` prove termination, byte
equality and preservation of disjoint reads from those four loop
entries. The source and destination must be separate, the destination
must avoid the code and the positive length must be below 2³¹.
RV64 compares the advancing destination pointer with its limit.
x86-64 compares an index with the length. Both checks are exact over
the represented range. Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpCopy BtcLean.Impl.ISA.X86.GetOpCopy`
and `lake build BtcLean.Impl.ISA.RV64.GetOpCapacity BtcLean.Impl.ISA.X86.GetOpCapacity`.

The RV64 reader shares its block proofs through
[`arrivesWith_block`](../../BtcLean/Impl/ISA/RV64/Path.lean).
With a permission map, `GetOp.capacityWithAccess` checks executable
text and aligned reads from the vector header and iterator.
`GetOp.checkedCopyGrowth` and `GetOp.checkedCopyReuse` require readable
source bytes and writable destination bytes over the payload length.
Those checks cover the loops from their first load through the last
branch. The surrounding calls and vector updates have separate obligations.

On a caller-supplied vector with enough capacity, `GetOp.bodyWithRoom`
combines the parser, capacity test, copy and final output stores. It
starts at the invalid opcode store and ends at the guard check. The
bound is on the length of the data returned by `Token.read`. No capacity
is required for a truncated push, a non-push or exhaustion. Replay
with `lake build BtcLean.Impl.ISA.RV64.GetOpRoom BtcLean.Impl.ISA.X86.GetOpRoom`.
The path audit checks that the proof includes the vector parser,
capacity test, reuse loop and opcode store on the same architecture.

Both `GetOp.returns_withRoom` proofs run from the linked entry through
the return instruction. They share the prologue, guard comparison and
register restoration proofs with the null-output case. The caller
supplies a separate 24-byte vector header and a disjoint buffer. Both
avoid the live guard and, on x86-64, the caller's return address.
The result specifies the three header words, every returned byte,
the cursor and opcode, the restored registers and all disjoint reads.
Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpVector BtcLean.Impl.ISA.X86.GetOpVector`.

When the caller requests a copy, a complete push larger than the output
vector's capacity takes the growth path. Starting at the signed size check,
`GetOp.alloc` reaches the relocated `_Znwm` with the requested length.
Starting at the old buffer test with a non-null pointer, `GetOp.release`
reaches `_ZdlPvm` with the pointer and capacity. The proofs check the two
spills and the return address. The table gives byte offsets relative
to the linked reader and the helper addresses before relocation.

| Machine | Helper | Start | Target | Return offset |
| --- | --- | ---: | ---: | ---: |
| RV64 | operator new | 300 | `0x85870e` | 318 |
| RV64 | sized delete | 350 | `0x8571fe` | 370 |
| x86-64 | operator new | 384 | `0xaff6c0` | 409 |
| x86-64 | sized delete | 450 | `0xafdb40` | 479 |

Both proofs stop on entry to the helper. Neither assumes a response
from the allocator. Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpAlloc BtcLean.Impl.ISA.X86.GetOpAlloc`.

Starting at the return offset of operator new, `GetOp.afterAlloc`
uses the fresh pointer and preserved operands to reload the spills
and run the entire copy. The reader then checks the old buffer.
`GetOp.skipRelease` proves the direct branch for a null pointer.
For a non-null pointer, `GetOp.afterRelease` starts at the return
offset of sized delete and recovers the saved operands.
`GetOp.install` writes the new pointer, finish and limit, then reaches
the cursor update. These proofs cover the caller instructions between
and after calls. They require separate contracts for the two responses.

Replay with `lake build BtcLean.Impl.ISA.RV64.GetOpInstall BtcLean.Impl.ISA.X86.GetOpInstall`.

On RV64, [`GetOp.checkedGrowth`](../../BtcLean/Impl/ISA/RV64/GetOpCheckedGrowth.lean)
starts with the branch selected for insufficient capacity. It includes
the checked path from the caller to that branch as a hypothesis.
It reaches offset 182 with the original opcode, length and cursor
ready for publication. It checks every instruction fetch, spill,
reload, payload byte and header access on that branch against the
same permission map.

`ViaGrowth` records a 16-byte-aligned stack and the exact operator new
entry, link, byte count and returned pointer. For a non-null old
pointer, `ViaRelease` records a second call with the old address and
capacity. A null old pointer takes only checked instructions after
allocation. The reader installs the fresh pointer and sets the finish
and limit to that pointer plus the payload length. The two contract
responses below are the only external steps. The parser and final
publication are separate from this result.

Replay with `lake build BtcLean.Impl.ISA.RV64.GetOpCheckedGrowth`.

#### C++ allocation contracts

The [RV64](../../BtcLean/Impl/ISA/RV64/GetOpRuntime.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/GetOpRuntime.lean) proofs take
a response function from a machine state to an optional successor.
An external edge requires the exact relocated entry PC, the mapped
helper bytes and a response from that function. The following are
assumptions on reached calls.

* `Allocator` requires normal return from operator new with the requested
  positive byte count available. The pointer is non-null and 16-byte
  aligned. The range admits reads and writes, has a representable end
  and avoids the old allocation and every live byte.
* `Releases` requires normal return from sized delete on the old
  non-null buffer with its original capacity. It preserves the fresh
  allocation byte for byte. The caller is responsible for passing an
  allocation eligible for deletion.
* `Resumes` returns to the actual link or pops the actual stack word.
  The contract preserves the specified integer registers, FS base on
  x86-64 and caller-designated live bytes. This includes the two spills.
  The caller reserves 16 bytes on RV64 and 24 on x86-64 including the
  return slot. The old allocation may be freed. Allocator-private
  memory outside the live bytes can change.

The assumptions exclude allocation failure, exceptions and nonreturn.
They specify no Script result. They do not prove allocator internals,
heap ownership or the enforceability of the memory permissions.

`GetOp.growth` composes these responses with the actual reader code
from the growth branch through the header stores. It proves equality
to the original source bytes before allocation. The path audit checks
that the proof uses both call sites, both contracts, the linked copy,
the null-buffer branch, both continuations and the header update.
Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpGrowth BtcLean.Impl.ISA.X86.GetOpGrowth`
and `lake env lean Verification/ISA/PathAudit.lean`.

Both [RV64](../../BtcLean/Impl/ISA/RV64/GetOpResult.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/GetOpResult.lean) prove
`GetOp.returns_vector` from the relocated entry to the retired return.
The proof splits on the parsed payload length. Every failed read leaves
the old allocation in place with an empty vector. A successful read
grows the vector exactly when its data exceed the old capacity. Only
that branch needs the runtime response assumptions. `GetOp.expand`
connects the allocation and copy to the linked cursor and opcode stores.
Both branches check the guard and restore the caller.

The caller marks the input, the vector header, the two references,
the local frame, the guard and the required code as live. It separates
the call slots from the saved words and the outputs. `Output.Retained`
preserves all live reads outside the frame, call slots, both reference
writes, the header and the old buffer. A fresh buffer is disjoint from
all live bytes. Replay with
`lake build BtcLean.Impl.ISA.RV64.GetOpResult BtcLean.Impl.ISA.X86.GetOpResult`.

The RV64 [checked vector return](../../BtcLean/Impl/ISA/RV64/GetOpCheckedResult.lean)
proves the same `VectorResult` under a single permission map. Its
`VectorPath` uses the pointer in the final header to identify the
result of operator new. The final instruction is a checked return.

* If the payload fits, [`checked_withRoom`](../../BtcLean/Impl/ISA/RV64/GetOpVector.lean)
  proves the whole call without any runtime contract. The header must
  be readable, writable and aligned. Only the payload length needs
  writable space in the existing buffer. This includes zero bytes for
  all failed reads.
* On growth, [`checkedExpand`](../../BtcLean/Impl/ISA/RV64/GetOpCheckedExpand.lean)
  uses the exact length from the parser to request space and publish
  the data. The growth trace checks the linked call sites, both sets
  of caller saves when needed, every copied byte and the final stores.
  The two runtime contracts above apply only at the reached entries.

Run `lake build BtcLean.Impl.ISA.RV64.GetOpCheckedResult` and
`lake env lean Verification/ISA/PathAudit.lean`.

The [x86-64 checked vector return](../../BtcLean/Impl/ISA/X86/GetOpCheckedResult.lean)
checks the same result from entry through RET. On growth, the path
records the exact allocation size and return link at offset 409.
After copying the payload it calls sized delete for a non-null old
buffer, with return link at offset 479. The final header contains
the allocation response pointer. The reader's permission map covers
the header, the input, the call stack including the pushed return
address, and the linked entries. The runtime supplies fresh readable
and writable storage in user space and preserves the live reads.
The runtime obligation applies only when the payload exceeds
capacity. Replay with
`lake build BtcLean.Impl.ISA.X86.GetOpCheckedResult`.

On both machines `SigOps.increment` starts just after the successful
reader result test and ends where the loop reloads the script length.
It checks the single signature and multisignature branches, including
the dependence on the previous opcode. The count occupies 32 bits.
RV64 sign-extends the result and x86-64 zero-extends it.

The [loop proofs](../../BtcLean/Impl/ISA/Core/README.md) invoke the
reader through the actual JAL or CALL and use the strict decrease
in unread bytes after every successful token. They start from a
tested cursor, count only parsed opcodes and stop at the guard check.
The size discriminator at object offset 28 selects inline data for
values up to 28. Larger values encode the length plus 29 and the
first machine word gives the data pointer. An external allocation
can still hold a short script.

Both `SigOps.returns_word` proofs run from the entry of the relocated
counter through its return. On RV64 the caller supplies the Boolean
in a1, a stable guard pointer slot, an even return address and an
aligned return from the nested reader. The reservation is 240 bytes
including the reader's 112. On x86-64 only the low byte of RSI must
represent the Boolean. The reservation is 168 bytes including the
nested return word and the reader's 88 bytes. The live guard is at
FS+40. Each proof checks the initial cursor selection, loop, guard
comparison, saved registers and return PC, assuming the two symbols,
the prevector, script and guard are separate from the reserved stack.
They use the successful-access machine and no runtime contract.

`SigOps.returns_getSigOpCount` gives the exact natural count when
20 times the byte length is below 2³¹. Replay with
`lake build BtcLean.Impl.ISA.RV64.SigOps BtcLean.Impl.ISA.X86.SigOps`.
The path audit checks that each return uses the first cursor test and
the loop, including the linked reader, increment and next cursor test.

[RV64.SigOps.checked_word](../../BtcLean/Impl/ISA/RV64/SigOps.lean)
checks the entire counter under a single permission map. It requires
executable images for both linked symbols, a readable guard slot and
canary, readable prevector fields and script, and two readable and
writable frames. The [nested call](../../BtcLean/Impl/ISA/RV64/SigOpCall.lean)
uses the 112 bytes below the counter and the output slots at SP+12
and SP+16. It returns to the Boolean test at offset 104.
The [loop](../../BtcLean/Impl/ISA/RV64/SigOpLoop.lean) proves the
remaining script is readable after each successful token.
It stops on the first failed read or at exhaustion, with no external
calls. `checked_getSigOpCount` gives the exact count under the same
size bound for either accuracy flag and both storage modes.

[X86.SigOps.checked_word](../../BtcLean/Impl/ISA/X86/SigOps.lean)
checks the zero-extended 32-bit result using executable counter and
reader images, a readable guard at FS+40, the prevector fields and
the script. The counter uses 72 writable stack bytes and reads
its return word. The nested reader uses the 96 bytes below this
frame, including the pushed link. The loop stops at exhaustion
or a failed read. Each successful read reduces the unread byte
count. `checked_getSigOpCount` gives the exact count for the same
size bound and both accuracy modes. Replay with
`lake build BtcLean.Impl.ISA.X86.SigOps`.

Run `lake env lean Verification/ISA/CoreCheck.lean` for a separate
finite comparison. On 287 scripts per machine it calls the reader
with no vector, an initially empty vector of exactly the required
capacity, and a full vector with five extra bytes of capacity relative
to the result. It also runs the complete counter in both modes. Inputs
include each possible leading byte alone, malformed pushes and 28- and
29-byte scripts. The checks cover the saved registers and return as
well as the result. The vector cases check the header, contents and
unchanged bytes around the copied prefix.

Another 60 calls per machine force growth for all four push encodings,
lengths one through five and every smaller starting capacity. Zero
capacity uses a null pointer. The test stops at the helper PCs, checks
the arguments and return addresses, overwrites caller-saved registers
and supplies sentinel bytes in the new allocation. The delete response
overwrites the old buffer. The reader must still return the expected
bytes, header, opcode and cursor. These runs simulate the helper
responses and exercise the actual linked reader instructions.

### Fork tokenizer

Run `lake build BtcLean.Impl.ISA.RV64.Lookup BtcLean.Impl.ISA.X86.Lookup`
to replay the [entry and lookup proofs](../../BtcLean/Impl/ISA/README.md#next-on-both-fork-builds).
On sufficient stack, an existing error or exhausted cursor returns false.
A live cursor reaches the one-byte or payload branch after the bounds
check and record lookup. The proof uses the signed 32-bit cursor from
the receiver and a represented script byte at that index. The caller
supplies the initialized tables and disjoint read regions.

Run `lake build BtcLean.Impl.ISA.RV64.OneByte BtcLean.Impl.ISA.X86.OneByte`
for the fork's one-byte returns. The 16-byte `runtime.writeBarrier`
object is in zero-filled memory at `0xa9bd00` and `0xfd5ef0`, respectively.
These proofs require its first four bytes to read as zero at the call.
The loader's initial contents do not establish that condition at run time.
The inventory also pins `runtime.gcWriteBarrier2`, `runtime.gcWriteBarrier3`,
`runtime.concatstring4` and `runtime.convT`. On RV64 the linker routed
these calls through separate eight-byte symbols. Run
`lake build BtcLean.Impl.ISA.RV64.Trampoline` for the four checked jumps.
The malformed-push proofs below reach both the string helper and the
interface conversion through their trampolines.

#### Write-barrier reservations

The fork's [reservation proofs](../../BtcLean/Impl/ISA/README.md#write-barrier-reservations-on-both-fork-builds)
start at the two linked runtime stubs or the shared helper. On RV64,
the stubs set x24 to 16 or 24 and jump to `0x7fff8`. On x86-64 they
set R11 and jump to `0x48dfc0`. Both builds load the machine at
goroutine offset 48, the processor at machine offset 208 and the next
free pointer and exclusive end at processor offsets `0x2550` and
`0x2558`. The caller supplies that layout and separates the frame
from the fields and code. The cursor write must avoid the code and,
on x86-64, the return address.

An exact fit returns immediately. RV64 saves three registers in a
216-byte frame and returns the old cursor in x24. Only x31 may also
change. On x86-64 the frame occupies 120 bytes below the return
word. The helper returns the old cursor in R11 and pops that word.
The proofs track register values and exact memory writes. They
establish no permission to use the reserved storage.

When the proposed cursor exceeds the end without wrapping, RV64
saves 23 more registers and calls `0x828c8` with the return address
at helper offset 118. On x86-64 the helper spills 12 more words,
including its current RBP at offset 48. The caller's original RBP
is already at offset 112. The helper then pushes the address at
offset 141 before entering `0x492360`.
The call proof ends at that PC.

`Barrier.retry` starts at the corresponding continuation. The
wrapper must have restored the stack pointer and goroutine, plus GP
and TP on RV64. The caller saves and return address must remain
intact. The x86-64 proof takes the post-call FS base and vector
lanes as inputs. The mapped reservation code restores the 23 or 12
values from memory and repeats the buffer lookup with the original
request. Given sufficient room in the resulting buffer, the helper
returns the new starting cursor and writes the advanced one. That
cursor can differ from the cursor before the flush.

##### Flush contract

`Barrier.returns` connects the two stubs to the fitting and oversized
paths. It uses a response only on the oversized path. The caller
provides the initial buffer fields, a nonwrapping addition, room
for this request in the reset buffer and the required code mappings.
On x86-64 XMM15 must be zero on entry.

The [RV64](../../BtcLean/Impl/ISA/RV64/Flushed.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/Flushed.lean) contracts apply
at a reached `runtime.wbBufFlush.abi0` entry. The linked bytes of
that wrapper must still be mapped after all the register saves and
the call. The proof checks the actual stack, goroutine, continuation
and buffer fields at that PC. The assumptions on the response are
as follows.

* The wrapper returns normally to its link or consumes the nested
  return word. It restores the stack and goroutine. On RV64 it
  preserves GP and TP. On x86-64 it preserves FS base and returns
  XMM15 zero. Other vector lanes can change.
* The goroutine still points to the same machine and processor.
  The exclusive limit is unchanged and the cursor is reset to
  processor offset `0x2560`. This models the reset in the
  [pinned Go runtime](https://github.com/golang/go/blob/go1.26.11/src/runtime/mwbbuf.go).
* The runtime leaves the designated live bytes intact. These include
  the reservation code and the 216-byte RV64 frame or the 120-byte
  x86-64 frame plus its original return word. The nested x86-64
  return slot lies below that frame. The runtime may change private
  storage outside the live ranges.

The linked retry computes the new comparison and advances the cursor.
The contract supplies no tokenizer value. The proofs do not check
the garbage collector, concurrent writes, preemption or permissions.
The caller must still show the buffer represents valid storage.

Run `lake build BtcLean.Impl.ISA.RV64.BarrierResult BtcLean.Impl.ISA.X86.BarrierResult`,
then `lake env lean Verification/ISA/BarrierCheck.lean` and
`lake env lean Verification/ISA/PathAudit.lean`. The finite comparison
executes both stubs on both targets for nine remaining capacities.
It checks the continuation at the flush call, then simulates a
response that changes the cursor and overwrites the saved integer
registers. On x86-64 it also clears XMM15, changes the other vector
lanes and checks that the retry leaves those post-call values intact.
In either case it checks the caller's integer registers on return,
the advanced cursor and the first word of the reservation.

#### Width-one reads with the barrier on

Run `lake build BtcLean.Impl.ISA.RV64.EnabledOne BtcLean.Impl.ISA.X86.EnabledOne`.
The [RV64](../../BtcLean/Impl/ISA/RV64/EnabledOne.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EnabledOne.lean) proofs cover every
represented in-range width-one read with sufficient stack and a nonzero
barrier flag. Both start at the linked entry and finish at the caller.
The three-word reservation returns to byte offset 158 on RV64 and
133 on x86-64. The buffer then receives the new record pointer, the
original record pointer and the original data pointer, in that order.
After the receiver stores, Lean checks all three words and the new
cursor, together with the nil data slice and `Token.read` result.

`Available` requires the mapped images, processor fields, buffer
bounds and live regions in the memory after the entry stores and call.
The stack used by the reservation, cursor and selected slots must
exclude the protected receiver, script, tables, code and caller saves.
The runtime preservation set also covers the helper's stack
across a flush so it can reload its saved registers. The
caller still has to establish this layout in the running process.
The conditional [flush contract](#flush-contract) is the only external
transition on this path.

`BarrierCheck.lean` also runs the linked tokenizer with a previous
one-byte push and a nonempty data slice. It checks all 178 width-one
opcodes on both machines with 16, 24 and 32 bytes left in the buffer.
These exercise the flush, exact fit and spare space cases.

#### Pushes and malformed input

Run `lake build BtcLean.Impl.ISA.RV64.Push BtcLean.Impl.ISA.X86.Push` for
the direct pushes. Both builds spill the receiver, reload the opcode width
and check the new slice bounds. The entry proofs cover every complete
payload of 1 through 75 bytes given a disabled barrier and the stated
frame conditions. The slice length fits a nonnegative int32, and the
capacity fits a nonnegative signed 64-bit Go int. The proofs also locate
the error branch on truncation. Its return uses the contracts below.

Run `lake build BtcLean.Impl.ISA.RV64.Field BtcLean.Impl.ISA.X86.Field`
to replay the PUSHDATA bounds checks. Both targets first test that the
field fits. They load 1, 2 or 4 bytes as an unsigned length, then compare
the low 32 bits as a signed integer against the remaining script length
and zero. For example, `4e 00 00 00 80` takes the negative-length branch.

Run `lake build BtcLean.Impl.ISA.RV64.Payload BtcLean.Impl.ISA.X86.Payload`
for the complete successful calls with sufficient stack and a disabled
barrier. Both machines advance the cursor and publish the slice before
returning to the saved address. For `4c 00` with capacity two, the pointer
remains at byte one and the slice has length and capacity zero. With spare
capacity the pointer advances to byte two. The caller can observe this
distinction even though both cases push the same empty value.

Run `lake build BtcLean.Impl.ISA.RV64.Success BtcLean.Impl.ISA.X86.Success`
to combine the paths. Given any successful `Token.read` at a represented
cursor, `returns_of_read` derives the machine path and its bounds from that
read. Its conclusion includes the new cursor, ordinal, selected opcode,
slice contents and a disjoint memory guarantee. It still requires stack
space and a disabled write barrier. It makes no claim about a failed read.

Run `lake build BtcLean.Impl.ISA.RV64.Concat BtcLean.Impl.ISA.X86.Concat`
for the failed reads. `concat_of_failed_read` starts at Next and reaches
`runtime.concatstring4` at `0x67e68` on RV64 and `0x46dbc0` on x86-64.
The machine passes a nil scratch buffer and four pointer-length pairs.
The second pair comes from the live opcode record. The third has length
37 for a truncated fixed push or length field and 35 for a bad payload
length. The proof checks the argument words and the saved return site.
It stops before the runtime reads any string contents.

Run `lake build BtcLean.Impl.ISA.StringArgs` to check the string reads
required by the helper. [Names](../../BtcLean/Impl/ISA/Names.lean)
uses the read-only ranges in [segments.tsv](segments.tsv). Their
exclusive endpoints are `0xa01430` on RV64 and `0xf499d0` on x86-64.
For each live record matching the pinned bytes, the name has 4–22 bytes
within that range. Given read permission for the segment, all four
strings are readable and their combined length is 59–79 bytes. These
checks bound the inputs independently of the generated message text.

Run `lake build BtcLean.Impl.ISA.RV64.Publish BtcLean.Impl.ISA.X86.Publish`
for the two stretches after the runtime calls. Starting at the return
site of `concatstring4`, `enter_box` checks that the caller stores 27
and the returned string at stack offsets 80, 88 and 96. It passes a
pointer to those words to `runtime.convT`. The type argument matches the
second word of the 32-byte read-only `txscript.Error,error` interface
table at `0x5d6480` on RV64 and `0xafd6e0` on x86-64. Starting at the
return site of `convT`, `returns_error` checks the receiver stores at
offsets 72 and 80 and a false return with the write barrier disabled.
Each of these individual proofs accepts arbitrary result words from
the preceding helper.

#### Go error contracts

Run `lake build BtcLean.Impl.ISA.RV64.Failure BtcLean.Impl.ISA.X86.Failure`
and `lake env lean Verification/ISA/PathAudit.lean`. On both targets
`returns_of_failed_read` starts at Next entry for a live cursor whose
`Token.read` fails. Under the hypotheses below the machine executes a
finite trace, restores the caller's state and retires a RET with false.
The error contains code 27 and a pointer to the concatenation of the
four input byte strings. The cursor, opcode pointer and previous payload
slice header remain unchanged. The opcode ordinal advances by one.
Preserving the bytes behind the slice requires `Span protect` and
`Footprint.Away` for that region, as shown in
[`Footprint.Preserves.byte`](../../BtcLean/Impl/ISA/Footprint.lean).

The [RV64](../../BtcLean/Impl/ISA/RV64/ErrorRuntime.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/ErrorRuntime.lean) definitions of
`ErrorCall` admit external transitions only at the two entry addresses
with the pinned symbol bytes mapped. The theorem quantifies over an
arbitrary response function satisfying `ErrorRuntime` at reachable calls
from this frame. [WithCalls](../../BtcLean/Impl/ISA/WithCalls.lean)
requires an ordinary fetched return as the final step.

| Assumption | What the caller proves | What the runtime supplies |
| --- | --- | --- |
| `concatstring4` at RV64 `0x67e68` or x86-64 `0x46dbc0` | Nil buffer, four nonempty readable strings, 59–79 bytes total, correct link | A non-nil readable string containing exactly those bytes in order, outside protected storage |
| `convT` at RV64 `0x26b98` or x86-64 `0x41de00` | The type argument matches the pinned itab. The 24 readable stack bytes hold the code and string header. | An aligned non-nil copy disjoint from the description and protected storage, preserving the description |
| Both calls | Mapped callee, call-site return address, live goroutine and stack | A finite return to the link, unchanged protected bytes, stable stack and goroutine, plus RBP, FS and XMM15 on x86-64 |

`ErrorLayout` states the mappings, readable ranges and protected bytes.
The initial stack must pass the guard and the barrier flag must stay
zero. The contract assumes successful allocation, a stable stack address
and the runtime's interpretation of the type descriptor. The proof checks
the type pointer against the pinned table. It does not execute the
allocator, prove live descriptor initialization or audit all machine
permissions. The enabled write barrier has separate call sites. Neither
of these two contracts supplies a Script result.

#### Failed reads with the barrier on

Run `lake build BtcLean.Impl.ISA.RV64.EnabledFailure BtcLean.Impl.ISA.X86.EnabledFailure`.
Both [RV64](../../BtcLean/Impl/ISA/RV64/EnabledFailure.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EnabledFailure.lean) start at
`Next` and return false for any failed `Token.read` at an in-range
cursor with sufficient stack. They share the proof through the
conversion return with the disabled case. The instructions install
the itab pointer before checking the flag. A nonzero flag selects
the two-word reservation. The caller logs the boxed pointer and
the previous data word before publishing the new pointer.

`ErrorBarrier` requires the [reservation conditions](#write-barrier-reservations)
at the reached boxing return, with the barrier flag stable and nonzero.
The flush must preserve the live caller data, receiver, saved return
state and the newly allocated box and message. On x86-64, the return
slot for the nested call can be overwritten again. It lies inside the
tokenizer's local frame and outside the protected caller reads.
Lean checks the two-word stores, the message after publication,
the advanced ordinal, the unchanged cursor, opcode and data slice
and the retired return. No external response selects failure.

#### Publishing pushes with the barrier on

Run `lake build BtcLean.Impl.ISA.RV64.EnabledPush BtcLean.Impl.ISA.X86.EnabledPush`.
The [RV64](../../BtcLean/Impl/ISA/RV64/EnabledPush.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EnabledPush.lean) proofs start
at the cursor update after the length checks. The tokenizer logs
the new and old opcode pointers, installs the new record and slice
bounds, then logs the new and old data pointers. The final store
publishes the backing address before the linked return.

`Pair.Two` requires the [reservation conditions](#write-barrier-reservations)
at the first call and again after the pair and slice header stores.
Both calls use the same processor and buffer limit. If exactly 16 bytes
remain, the first request fits and the second must flush. If the first
request flushes, the second starts 16 bytes past the reset cursor.
The proof checks the words when each pair is written. A later flush
can consume the first pair. Only the caller's protected bytes must
survive both reservations.

#### Complete reads with the barrier on

Run `lake build BtcLean.Impl.ISA.RV64.EnabledResult BtcLean.Impl.ISA.X86.EnabledResult`.
Both [RV64](../../BtcLean/Impl/ISA/RV64/EnabledResult.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/EnabledResult.lean) prove
`returns_next_enabled` with a nonzero flag, no prior error and
sufficient stack. [LiveOutcome.result](../../BtcLean/Impl/ISA/LiveOutcome.lean)
gives one exactly when the suffix yields a token. Exhaustion leaves
the receiver unchanged. A malformed push installs a boxed error.

The live cursor supplies the script, tables, capacity and clear
error field. The successful read uses one three-word reservation for
a one-byte token or two two-word reservations for a push. The protected
region includes all 88 receiver bytes, the script, the tables, the
flag and the caller's saved words. On x86-64 it also includes the
opcode spill used by a prefixed push. The proof checks the suffix,
opcode, ordinal and every byte of the returned payload. The only
admitted external steps are calls to the mapped string, conversion
and flush helpers under their respective contracts.

#### Complete reads with the barrier off

The [RV64](../../BtcLean/Impl/ISA/RV64/Failure.lean) and
[x86-64](../../BtcLean/Impl/ISA/X86/Failure.lean) proofs establish
`returns_next` for a represented tokenizer with
no prior error, covering exhausted scripts, rejected pushes and successful
tokens. [Outcome.result](../../BtcLean/Impl/ISA/Outcome.lean) equates the
return word with the presence of a token in the Lean read of the suffix.
`Outcome.report` converts this result to the scanner's interface. The
scanner's `run_of_next` admits the same external relation as the tokenizer.
The `next_returns` proofs below establish its loop invariant.

For a separate source comparison, build the existing 535-case scanner
driver against the pinned fork's local txscript replacement. Use the
root module so the driver gets the same replacements as the Linux builds.

```sh
src=$(mktemp -d "$cache/scan.XXXXXXXX")
git -C "$btcd" archive 4024e5693afc1284a35e3e4107b7e490ab2a666c | tar -xf - -C "$src"
driver="$PWD/Verification/Btcd/ScriptVM/opsuccess"
go -C "$src" build -mod=readonly -o "$cache/opsuccess-fork" "$driver/main.go"
(cd "$driver" && "$cache/opsuccess-fork")
```

The fork matched Lean on 183 hits, 264 exhausted inputs and 88 malformed
inputs. Two hits occurred before a malformed suffix. This comparison
runs host Go code and makes no claim about machine-level returns.

To run the same 535 scripts through both linked scanners, use an
absolute cache path. After building the fork driver above, run

```sh
go -C Verification/ISA run . "$cache"
(cd "$driver" && BTCLEAN_ISA_CACHE="$cache" "$cache/opsuccess-fork")
```

The driver runs the source comparison, builds both scanner modules,
then feeds the same corpus to [ScanCheck](ScanCheck.lean). It loads the
file-backed Go segments, sets the live opcode table pointer and enables
the barrier with 0, 16, 64 and 4096 bytes free. The linked instructions
execute in the Lean machine model. The three helper responses concatenate
the error message, copy the boxed error and reset the barrier buffer.
Each case checks the return, error classification and final cursor.
An independent walk over `Token.read` predicts reservations, including
resets on overflow. All 4280 executions matched. The 4096-step limit
belongs to this finite comparison. The scanner theorems use induction.

### OP_SUCCESS scanner

Run `lake build BtcLean.Impl.ISA.RV64.ScanResult BtcLean.Impl.ISA.X86.ScanResult`
to replay both [scanner proofs](../../BtcLean/Impl/ISA/README.md#scripthasopsuccess-on-both-fork-builds).
Each proof starts at the symbol entry with sufficient stack, executes the
stores that initialize the tokenizer and checks the loop and epilogue.
On x86-64 the last two 16-byte stores overlap by eight bytes. The proof
tracks both writes and carries the ABI zero value of XMM15 across calls.

The `initial_input` proofs derive the first tokenizer input from the
original slice, disjointness, initialized tables and a disabled barrier.
The companion `fresh` and `saved_caller` proofs check cursor zero,
ordinal minus one and the saved caller words.
For scripts of length below 2³¹ with a valid slice capacity below 2⁶³,
`returns_scan` uses the actual return proof of Next at every suffix.
The only external calls in the relation are the two [Go error
helpers](#go-error-contracts). The contracts cover every call state
satisfying `Ready`, including cursors inside a push that this particular
scan will skip. Protected reads outside the combined
stack region survive each iteration. That region spans 224 bytes on
RV64 and 248 bytes on x86-64, including the nested return slot on
x86-64. Each proof recovers the original script bytes, mapped code,
opcode records and success flags before the next iteration.
The induction uses `Token.read_progress` each time the
scanner continues. A successful read advances past the payload, so an
OP_SUCCESS byte inside pushed data cannot end the scan.

With the barrier enabled, `returns_scan_enabled` proves the same
Boolean result, caller restoration and script preservation. The
scanner starts with a cursor inside its processor's buffer or at the
exclusive end. The goroutine's machine pointer, the machine's processor
pointer and the buffer's end pointer are protected across calls. The
cursor word can change. The proof derives the next cursor bounds from
the last reservation after each successful read. A request can fill
the buffer exactly and the next request can trigger a flush.

`EnabledRuntime` requires the [error contracts](#go-error-contracts)
and the [reservation conditions](#write-barrier-reservations) for every
state satisfying `LiveReady` and the calling convention. These include
states at suffixes the scanner skips. The barrier's own stack saves,
the mutable cursor and the reserved slots are separate from the
protected caller memory. Only the mapped flush helper can take an
external step during a reservation.

### One-byte tokenizer

The [release proof](../../BtcLean/Impl/ISA/RV64/Tokenizer.lean) uses 30
block invocations for 78 distinct instructions across the two paths. Of
these, 50 are in Next, four in the entry stubs and 24 in the reservation
routine. The enabled path includes the linked runtime return. Both paths
use the original theorem statements via `type_of%`.
[PathAudit](PathAudit.lean) traverses types and proof terms, checks that
the original results reach their manual step rules and requires the new
results to reach `finishes_block` without either manual rule.
It also checks both fork scanner proofs and their stopped, one-byte and
direct-push tokenizer paths against the corresponding ISA's block rule.
Each `returns_scan` proof must reach the live tables, `returns_next`
and the loop proof.

Count the execution proof bodies from the line after `:= by` through the
last tactic, including comments and continuations. The nine original
bodies have 258 lines, or 3.31 per instruction. The nine block bodies
have 197, or 2.53 per instruction. The original entry lemma also handled
the stopped branch. The new proof assumes the same live entry as the two
return theorems. The entire new file is 265 lines with declarations and
documentation. Five shared `_of_paths` lemmas contribute 249 body lines
to both versions, in addition to the common representation and field lemmas.

Three warm invocations of `/usr/bin/time -p lake env lean` on the new
module took 4.12, 4.21 and 4.18 seconds. Rechecking the original five
modules separately in order (`Tokenizer`, `TokenizerLookup`,
`TokenizerOneByte`, `WriteBarrier`, `TokenizerBarrier`) took a combined
18.51, 18.53 and 18.68 seconds. Those totals include five process starts,
the shared lemmas and extra claims. The new module imports their compiled
contracts. These are incremental replay measurements.

### Open obligations

The four finality paths and the four-way push proofs have
permission-checked returns. The [joint Sail proof](SailVerifySequenceJoint.lean)
covers both RV64 returns for the zero-flag push sequence with an
empty unlocking script. The [two-script proof](SailVerifySplitJoint.lean)
covers one nonempty push on each side with flags clear.
The [OP_DUP proof](SailVerifyDupJoint.lean) pairs both RV64
returns with one unlocking push and the single locking opcode.
With two unlocking pushes, [Core's paired prefix](SailVerifyKeyHashEnter.lean)
returns from the first interpreter and grows the array for the copied
key in the second. The [19-byte fill](SailVerifyKeyHashFill.lean)
uses the resolved import after a first byte store. The
[constructor and Write call](SailVerifyKeyHashWrite.lean) use the
same live key. The [signed ALL example](SailVerifyKeyHash.lean)
checks the key bytes through the actual SHA-256 pointer and length.
The [dependency audit](SailVerifyKeyHashAudit.lean) follows these
steps through the Write request, before any hash response.

The [hash continuation](SailVerifyKeyHashReturned.lean) resumes
from that same call for each independent choice of private scratch
in the four SHA-256 and RIPEMD-160 services. Sail covers the client
instructions between calls, including the RIPEMD-160 constructor.
The services themselves use the existing memory-level hash models.
The [comparison](SailVerifyKeyHashCompare.lean) reads the two actual
20-byte operands, then follows every admitted comparison reply
through the release of both slots. The [signed example](SailVerifyKeyHashMatch.lean)
reaches the equality bit in register x8 at EvalScript +6270.
The [comparison audit](SailVerifyKeyHashCompareAudit.lean) covers
the operand reads, hashes and actual release paths.

For a [mismatching commitment](SailVerifyKeyHashReject.lean),
all admitted hash and comparison responses reach error eleven
and a zero verifier result. The paired trace executes the reader
release, the locking interpreter return and stack cleanup through
the public VerifyScript return. It restores the callee-saved registers.
The [two examples](SailVerifyKeyHashRejectExample.lean) change the
first commitment byte with one-byte pushes and with two 520-byte
pushes. Each gives a connected return witness. The
[return audit](SailVerifyKeyHashRejectAudit.lean) follows both
examples and the selected clear-flags rejection rule.

For a [matching commitment](SailVerifyKeyHashPositive.lean), the
RV64 interpreter pops the one-byte result, reads the last token and
reaches the CHECKSIG handler. The [paired call](SailVerifyKeyHashSignature.lean)
takes the original two readable vectors, base signature version,
clear flags and the actual +7352 link. The earlier hash scratch
choices and admitted comparison replies stay universally quantified.
[Both ALL examples](SailVerifyKeyHashSignatureExample.lean) supply
their own third input and coin. The [audit](SailVerifyKeyHashSignatureAudit.lean)
checks each witness through helper entry, before script construction.

The [signature path](SailVerifyKeyHashPath.lean) pairs each client
segment through script construction, deletion and both encoding
tests. Zero shifts, growth, release and disjoint copies use the
[original responder](SailVerifyKeyHashService.lean). Copies use the
measured count and writable interval. The [growth path](SailVerifyKeyHashGrowth.lean)
specifically copies one to three header bytes at the +134 link.
The [checker call](SailVerifyKeyHashChecker.lean) loads the script
object through x13, with the stored length at +28. Its contents agree
with the independent signature deletion. The [two witnesses](SailVerifyKeyHashCheckerExample.lean)
reach the indirect call with link +530. The
[checker audit](SailVerifyKeyHashCheckerAudit.lean) follows these
paths through checker entry, before hashing.

The [selected call](SailVerifyKeyHashSelected.lean) pairs the key
and signature copies and reaches the signing method supplied by
the last byte. This entry claim covers every legacy method. For
[SINGLE with no matching output](SailVerifyKeyHashSingle.lean),
the checked copy and final return resume the same checker at +316.
[Two weighted inputs](SailVerifyKeyHashSingleExample.lean) supply
method 0x83 and read the same 32 bytes through x10. Their expected
signature tests differ. The [audit](SailVerifyKeyHashSingleAudit.lean)
stops before the client invokes the key parser.

On this missing-output SINGLE path, a parseable key
and [two full-width scalars](SailVerifyKeyHashParsePair.lean)
in range with nonzero first bytes allow the [verifier](SailVerifyKeyHashVerified.lean)
to return the signature bit at +342. The two later returns reach
EvalScript +7352, where x10 reports helper success and the stack
byte at +202 holds that bit. The [weighted proof](SailVerifyKeyHashResultCall.lean)
pairs the client for each allowed SEC1, compact initialization,
compact parse, normalization and verification reply under a faithful
object representation. These five routines remain services. Their
writable spans preserve all linked client code. The
[witness](SailVerifyKeyHashResultTrace.lean) and
[audit](SailVerifyKeyHashResultAudit.lean) cover the same caller
and selected input through publication of the byte.

The [paired public proof](SailVerifyKeyHashPublic.lean) follows
both CHECKSIG outcomes to the original caller. Both branches release
the input vectors. Only true allocates a one-byte result. The
[interpreter and public returns](SailVerifyKeyHashExit.lean) retire
in both models, restore the callee-saved registers and report the
decision in x10 and the status at 0x4000. The scope is a weighted
matching two-push input under clear flags, a parseable key, two
unpadded 32-byte in-range signature fields and missing-output SINGLE.

[Both inputs](SailVerifyKeyHashPublicCases.lean) exercise method
0x83 on input 2 under every faithful object representation. With
the [concrete representation](SailVerifyKeyHashPublicExample.lean)
the signed input returns one and status zero. The changed scalars
return zero and status two. The [public audit](SailVerifyKeyHashPublicAudit.lean)
checks both paths back to the paired client instructions and
the original service contracts.

On the regular signing path, the [paired signer](SailVerifyKeyHashWriterEnter.lean)
uses the same selected entry and measured method. Client instructions
retire in both models. The [service edges](SailVerifyKeyHashWriterService.lean)
retain the original SHA writes, finalizers and result fill. All
methods except missing-output SINGLE reach the output test at +690
with the version and [ordered input prefix](SailVerifyKeyHashWriterPrefix.lean).
The input proof needs a key of the checked shape and matching hash.
Parsing comes later. The [witness](SailVerifyKeyHashWriterWitness.lean)
and [audit](SailVerifyKeyHashWriterInputAudit.lean) cover the source
index, both CompactSize forms and the sequence choice.

The [effective outputs](SailVerifyKeyHashWriterOutputs.lean)
continue from that same input prefix. NONE has no rows. In-range
SINGLE uses an all-ones amount and an empty script for each
earlier output. The [regular writer](SailVerifyKeyHashWriterMessage.lean)
then appends the original lock time and all four bytes of the method
word. At +740 the SHA receiver records the independent signing
preimage. The [witness](SailVerifyKeyHashWriterMessageWitness.lean)
and [audit](SailVerifyKeyHashWriterOutputAudit.lean) connect the
selected caller to this point before finalization.

The [digest path](SailVerifyKeyHashWriterDigest.lean) retains
the original clear request, both SHA finalizers and the write
between them. The [checked return](SailVerifyKeyHashWriterHash.lean)
pairs the final client segment through RET. All 32 bytes at the
returned x10 pointer agree with the selected regular legacy digest.
The [witness](SailVerifyKeyHashWriterHashWitness.lean) and
[audit](SailVerifyKeyHashWriterHashAudit.lean) link the full
writer and both finalizers to the same checker at +316. The
comparison with the independent Script test here uses the
measured arguments before the parser runs.

For a parseable key and two unpadded, in-range 32-byte scalars,
the [regular caller](SailVerifyKeyHashWriterPublic.lean) continues
through the same parser, normalizer and ECDSA services used by the
missing-output SINGLE proof. The paired client instructions take
every admitted response through both checker returns and the
public status under clear flags and a faithful representation.

The [two ALL fixtures](SailVerifyKeyHashWriterCases.lean) spend
the same coin. One signature byte differs. In each
[paired execution](SailVerifyKeyHashWriterExamples.lean) the
receiver carries the same 172-byte preimage. Reading the 32 bytes
at the returned x10 gives the same digest. VerifyScript returns
one with status zero for the signed transaction and zero with
status two for the changed signature. The [audit](SailVerifyKeyHashWriterPublicAudit.lean)
checks the universal response path and its two concrete witnesses.

For lax DER, the [variable-width moves](SailVerifyKeyHashParserMove.lean)
use the existing transfer contract. Each resolved copy uses the
measured source, destination and count, including zero. It agrees
with the pool responder where that partial function supplies a
reply. An absent upper field skips its copy. A field wider than
32 significant bytes leads directly to a compact reset. A fitting
field outside the group order takes the normal call first.

The [paired verifier](SailVerifyKeyHashParserVerified.lean)
retains these [response paths](SailVerifyKeyHashParserCalls.lean)
through normalization and the verifier return at +342. The
[audit](SailVerifyKeyHashParserCallsAudit.lean) follows each
checked client segment and the admitted service effects.

The [shared checker](SailVerifyKeyHashParserBranches.lean)
uses the measured terminal byte on a weighted input with two
complete pushes, a key of recognized shape and the matching P2PKH
commitment. Only a SINGLE input without a corresponding output
takes the exceptional path. All other methods use the regular
writer. Both routes retain the original allocations and caller.

For a parseable public key and any successful lax DER parse,
[publicCall](SailVerifyKeyHashParserPublic.lean) proves paired
returns for all admitted replies under a faithful representation
and clear flags. There is no scalar width or range premise. The
[witness](SailVerifyKeyHashParserPublicWitness.lean) and
[audit](SailVerifyKeyHashParserPublicAudit.lean) follow the
original x10 digest, Boolean and status through both returns.

[Rejection](SailVerifyKeyHashParserRejected.lean) covers the
early zero return on a failed public key parse and the malformed
signature return after initialization. Under the same two-push,
matching P2PKH and faithful representation hypotheses,
[outcome](SailVerifyKeyHashParserOutcome.lean) selects rejection
or verification for every method byte. The key must still have a
recognized shape. The [witness](SailVerifyKeyHashParserExecution.lean)
and [audit](SailVerifyKeyHashParserRejectAudit.lean) retain the
same caller, measured digest, Boolean and status on either path.

The [four long signatures](SailVerifyKeyHashParserCases.lean)
each fill a 520-byte push. With clear flags, the signed ALL and
missing-output SINGLE examples both return one with status zero.
The group order as a scalar yields a zero pair and proceeds to
verification. The malformed INTEGER length fails during parsing.
Both [public returns](SailVerifyKeyHashParserExamples.lean) give
zero with status two. The [audit](SailVerifyKeyHashParserExamplesAudit.lean)
checks the distinct parser paths and the measured digest on each
of the four executions.
Other paths still need their own access,
runtime and Sail proofs. Open cases include stack growth on the
fork and the full set of interpreter paths after `GetScriptOp`.
For the final spend theorem each client must handle success and failure,
including construction errors, with audited runtime and crypto contracts.
No contract may supply a Script verdict. A cross-client agreement theorem
needs four refinements for the same flags, ordered coins, index and transaction.
