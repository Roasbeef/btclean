import BtcLean.Impl.ISA.RV64.GoRuntimeSchnorr
import BtcLean.Impl.ISA.RV64.ModelCode
import BtcLean.Impl.ISA.RV64.ModelLinked
import BtcLean.Impl.ISA.RV64.TapscriptCalls

/-!
  # The example memory holds the code of the tapscript signature check on RV64

  Checked claims:
  * The example memory holds the code and the constants of the BIP341 signature
    hash and of the verifiers for key paths and for tapscripts.
  * The linked writers and hash functions give the facts that these functions need,
    and one library meets the contracts of the runtime and of the BIP340 package.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools CallTools)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {c : Scene} {depth fee most : Nat}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- Check a list entry by entry. -/
local macro "find_symbols" l:ident : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by find_symbol $l, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

private theorem hash_texts : ∀ t ∈ Taproot.texts, t ∈ code := by
  unfold Taproot.texts
  find_symbols code

private theorem hash_constants : ∀ t ∈ Taproot.constants, t ∈ data := by
  unfold Taproot.constants
  find_symbols data

private theorem verifier_texts : ∀ t ∈ [(Taproot.method, btcdRV64TaprootSigVerifierVerify),
    Taproot.annexed false,
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline),
    (btcdRV64BufferBytesBase, btcdRV64BufferBytes), (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify)], t ∈ code := by
  simp only [Taproot.annexed, Bool.false_eq_true, ite_false]
  find_symbols code

private theorem parse_texts : ∀ t ∈ [(Taproot.parse, btcdRV64ParseTaprootSigAndPubKey),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64SchnorrSignatureParseBase, btcdRV64SchnorrSignatureParse),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT)], t ∈ code := by
  find_symbols code

private theorem script_texts : ∀ t ∈ [Taproot.makerText, Taproot.dispatchText, Taproot.scriptText,
    Taproot.annexed true,
    (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion)], t ∈ code := by
  simp only [Taproot.annexed, ite_true]
  find_symbols code

private theorem word (price : Runtime.fare most ≤ fee) : 32 ≤ fee := by
  unfold Runtime.fare at price
  omega

/-- The runtime and the code of the BIP341 signature hash. -/
theorem taproot_hash (l : c.Fits) (deep : 0x1000 ≤ depth) (price : Runtime.fare most ≤ fee)
    (fits : most ≤ 2 ^ 40) :
    Taproot.Tools permissions (library arena) arena.strict depth given c.start 0x1000 fee most where
  texts t at_ := linked l (hash_texts t at_)
  constants t at_ := constant l (hash_constants t at_)
  types k := constant l (type_sub k)
  makes := Runtime.makes usable
  buffer := (linkage l).writes usable (by omega) (by decide) (by
    unfold Runtime.fare at price
    omega)
  sha := (Runtime.sha usable (word price)).toShaCalls
  wire := (linkage l).wires usable (by decide) (word price)
  writers := (linkage l).writers usable (by omega) (by decide) price
  tagged := (linkage l).tagged usable (by omega) (by decide) (by
    unfold Runtime.fare at price
    omega)
  deep := deep

/-- The runtime and the code of the check of a signature under BIP341. -/
theorem taproot_tools (l : c.Fits) (deep : 0x1000 ≤ depth)
    (price : Runtime.fare most ≤ fee) (fits : most ≤ 2 ^ 40) :
    BuildTools permissions (library arena) arena.strict depth given c.start 0x1000 fee most where
  verify := {
    hash := taproot_hash l deep price fits
    texts := fun t at_ => linked l (verifier_texts t at_)
    table := constant l (by find_symbol data)
    annex := (linkage l).digests usable (by omega) (by decide) (word price)
    schnorr := Runtime.schnorr
    quiet := by
      obtain ⟨read, held, off⟩ := (loop_image l).barrier
      exact ⟨⟨held.1, fun i lt => ⟨read.2.2 i lt, held.2 i lt⟩⟩, off⟩ }
  parse := {
    texts := fun t at_ => linked l (parse_texts t at_)
    type := constant l (by find_symbol data)
    schnorr := Runtime.schnorr
    errors := Runtime.raises usable }
  text := linked l (by find_symbol code)

/-- The runtime and the code of the check of a signature in a tapscript. -/
theorem leaf_tools (l : c.Fits) (deep : 0x1000 ≤ depth)
    (price : Runtime.fare most ≤ fee) (fits : most ≤ 2 ^ 40) :
    CallTools permissions (library arena) arena.strict depth given c.start 0x1000 fee most where
  build := taproot_tools l deep price fits
  texts t at_ := linked l (script_texts t at_)

end BtcLean.Impl.ISA.RV64.Model
