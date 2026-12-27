import BtcLean.Impl.ISA.RV64.GoRuntimeSchnorr
import BtcLean.Impl.ISA.RV64.KeyPathEntry
import BtcLean.Impl.ISA.RV64.SpendProgram

/-!
  # The code of a Taproot key spend in the concrete state on RV64

  Checked claims:
  * The concrete memory holds the code of the Taproot key spend and of the
    BIP341 signature hash.
  * The linked writers and hash functions give the facts that both need, and the
    library of simple functions meets the other contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools)

set_option maxRecDepth 32768

variable {unlocking locking : List UInt8} {wit : Wit}

private theorem tap_sub : ∀ t ∈ Taproot.texts, t ∈ Digest.codeParts ++ code := by
  simp only [Taproot.texts]
  pick_images

private theorem verifier_sub : ∀ t ∈ [(Taproot.method, btcdRV64TaprootSigVerifierVerify),
    Taproot.annexed false,
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline),
    (btcdRV64BufferBytesBase, btcdRV64BufferBytes), (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify)], t ∈ Digest.codeParts ++ code := by
  simp only [Taproot.annexed, Bool.false_eq_true, ite_false]
  pick_images

private theorem parse_sub : ∀ t ∈ [(Taproot.parse, btcdRV64ParseTaprootSigAndPubKey),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64SchnorrSignatureParseBase, btcdRV64SchnorrSignatureParse),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT)], t ∈ Digest.codeParts ++ code := by
  pick_images

private theorem constant_sub : ∀ t ∈ Taproot.constants, t ∈ Digest.constantParts ++ data := by
  simp only [Taproot.constants]
  pick_images

/-- The heap that one call takes at most if no message has more than 600 bytes. -/
def toll : Nat := fare 600

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The runtime and the code of the BIP341 signature hash. -/
theorem taproot_hash : Taproot.Tools access (Responds respond) arena.strict 0x10000 Input
    (mem unlocking locking wit) 0x1000 toll 600 where
  texts t at_ := code_linked one two (tap_sub t at_)
  constants t at_ := data_held one two (constant_sub t at_)
  types k := data_held one two (type_sub k)
  makes := responds ▸ Runtime.makes usable
  buffer := responds ▸ (linkage one two).writes usable (by decide) (by decide) (by decide)
  sha := responds ▸ (Runtime.sha usable (by decide) performs (by decide)).toShaCalls
  wire := responds ▸ (linkage one two).wires usable performs (by decide) (by decide)
  writers := responds ▸ (linkage one two).writers usable (by decide) (by decide) le_rfl
  tagged := responds ▸
    (linkage one two).tagged usable performs (by decide) (by decide) (by decide)
  deep := by decide

/-- The runtime and the code of the signature check of a Taproot key spend. -/
theorem taproot_tools : BuildTools access (Responds respond) arena.strict 0x10000 Input
    (mem unlocking locking wit) 0x1000 toll 600 where
  verify := {
    hash := taproot_hash one two
    texts := fun t at_ => code_linked one two (verifier_sub t at_)
    table := data_held one two (by pick_image)
    annex := responds ▸
      (linkage one two).digests usable performs (by decide) (by decide) (by decide)
    quiet := ⟨(Low.input (by decide)).mono fun _ input => ⟨trivial, input⟩,
      barrier_off one two⟩ }
  parse := {
    texts := fun t at_ => code_linked one two (parse_sub t at_)
    type := data_held one two (by pick_image)
    schnorr := responds ▸ schnorr
    errors := responds ▸ raises usable }
  text := code_linked one two (by pick_image)

/-- The code of OP_1. -/
theorem push_code : PushCode ⟨access, arena.strict, thread, Input, mem unlocking locking wit, 0, 0,
    1003⟩ (Responds respond) where
  text := code_linked one two (by pick_image)
  jump := code_linked one two (by pick_image)
  make := code_linked one two (by pick_image)
  type := data_held one two (by pick_image)
  barrier := ⟨⟨by decide, readable (by decide)⟩, Low.input (by decide), barrier_off one two⟩
  alloc := responds ▸ allocates usable

end BtcLean.Impl.ISA.RV64.Example
