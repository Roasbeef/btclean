import BtcLean.Impl.ISA.RV64.GoRuntimeBuffer
import BtcLean.Impl.ISA.RV64.GoRuntimeSchnorr
import BtcLean.Impl.ISA.RV64.KeyPathEntry
import BtcLean.Impl.ISA.RV64.SpendProgram

/-!
  # The code of a Taproot key spend in the concrete state on RV64

  Checked claims:
  * The concrete memory holds the code of the Taproot key spend and of the
    BIP341 signature hash.
  * The library of simple functions meets the contracts of both.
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

private theorem most_fits : arena.strict.charge 600 ≤ 600 ∧ arena.strict.charge 32 ≤ 600 := by
  decide

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The runtime and the code of the BIP341 signature hash. -/
theorem taproot_hash : Taproot.Tools access (Responds respond) arena.strict 0x10000 Input
    (mem unlocking locking wit) 0x1000 600 600 where
  texts t at_ := code_linked one two (tap_sub t at_)
  constants t at_ := data_held one two (constant_sub t at_)
  types k := data_held one two (type_sub k)
  makes := responds ▸ Runtime.makes usable
  buffer := responds ▸ collects usable (by decide) most_fits.1 most_fits.2
  sha := responds ▸ (Runtime.sha usable most_fits.2).toShaCalls
  wire := (responds ▸ Runtime.wire : WireCalls _ _ _ _ _).runs
  deep := by decide

/-- The runtime and the code of the signature check of a Taproot key spend. -/
theorem taproot_tools : BuildTools access (Responds respond) arena.strict 0x10000 Input
    (mem unlocking locking wit) 0x1000 600 600 where
  verify := {
    hash := taproot_hash one two
    texts := fun t at_ => code_linked one two (verifier_sub t at_)
    table := data_held one two (by pick_image)
    annex := responds ▸ annexes usable (by decide) most_fits.1 most_fits.2
    schnorr := responds ▸ schnorr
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
