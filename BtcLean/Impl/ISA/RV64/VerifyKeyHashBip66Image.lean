import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Result
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingMemory
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInput
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The two RV64 signature encoding images

  The interpreter's static memory includes the adjacent strict
  encoding and public key checks. The sequence permissions admit
  the exact strict helper range.

  Checked claims:
  * Both encoding entry points are present and executable at startup.
  * The same holds after any writes preserving the static bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

/-- The linked caller is loaded and executable in the current memory. -/
def Caller (m : Memory) : Prop :=
  Text.Mapped coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding m ∧
  TextAccess permissions coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding.size

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The P2PKH fixture's static bytes include the exact checked
entry point of both the caller and the strict encoding helper. -/
theorem loaded (image : ImageAt hash m) (size : hash.length = 20) :
    Caller m ∧ Linked m :=
  ⟨⟨image.mapped size (imageIndex coreRV64CheckSignatureEncodingBase) rfl (by decide +kernel),
    executable .signatureEncoding (by decide +kernel)⟩,
    ⟨image.mapped size (imageIndex coreRV64IsValidSignatureEncodingBase) rfl (by decide +kernel),
    executable .strict (by decide +kernel)⟩⟩

/-- Both routines are loaded and executable in the initial P2PKH
memory for any commitment and caller transaction storage. -/
theorem initial (size : hash.length = 20) :
    let m := VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))
    Caller m ∧ Linked m :=
  loaded (fun _ _ => rfl) size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
