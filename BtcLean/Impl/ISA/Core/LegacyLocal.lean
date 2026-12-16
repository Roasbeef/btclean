import BtcLean.Impl.ISA.Core.LegacyEncodedKeyHash
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # The Core checker's two local copies

  At the legacy hash call the checker has copied the public key,
  removed the signature's final byte and passed that byte as the hash
  type. Reading these arguments gives the same functional ECDSA test
  as reading both original vectors. Linked hashing and verification
  still require execution proofs.

  Checked claims:
  * The copied key's tag determines the original key length.
  * The local operands give the same check as the two stack items.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1

/-- The local public key is a byte array whose tag gives its length. -/
def localKey (m : Memory) (pub : Word) : List UInt8 :=
  ShaReply.argument m pub (word (Spend.keySize (UInt8.ofBitVec (m pub))))

/-- Compute the expected signature check from the local key, shortened
signature vector, processed script and separate hash type. -/
def checkLocal (m : Memory) (p obj pub vec : Word) (method : UInt32) : Bool :=
  Ecdsa.verifyEncoded false (localKey m pub) (item m vec)
    (signingHash (signingBytes m p obj method)).bytes

variable {m : Memory} {p obj pub vec buf limit array ptr address : Word}
  {sig key : List UInt8} {method : UInt8}

private theorem keyFits (shape : Spend.HasKeyShape key) : key.length < 2 ^ 64 := by
  rcases key with _ | ⟨tag, rest⟩
  · decide
  rw [Spend.HasKeyShape, Spend.keySize] at shape
  split_ifs at shape <;> omega

/-- For a key of the required shape the copied tag selects exactly
the original payload, including its final byte. -/
theorem readLocalKey (shape : Spend.HasKeyShape key)
    (bytes : ∀ j, ∀ hj : j < key.length, m (pub + word j) = key[j].toBitVec) :
    localKey m pub = key := by
  apply ShaReply.reads _ (keyFits shape) bytes
  rcases key with _ | ⟨tag, rest⟩
  · simp [Spend.HasKeyShape] at shape
  have zero : m (pub + word 0) = tag.toBitVec := bytes 0 (by simp)
  have head : m pub = tag.toBitVec := by simpa [word] using zero
  rw [Spend.HasKeyShape] at shape
  simp [head, shape]

/-- The expected signature check on the two local copies and measured
last byte equals the check on the two original input vectors. -/
theorem checkLocal_eq (shape : Spend.HasKeyShape key) (last : sig.getLast? = some method)
    (bound : sig.length ≤ 520) (stack : StackItems.Contents m array [(ptr, sig), (address, key)])
    (shorter : Output.Holds m vec buf limit sig.dropLast)
    (bytes : ∀ j, ∀ hj : j < key.length, m (pub + word j) = key[j].toBitVec) :
    checkLocal m p obj pub vec method.toUInt32 = checkSignature m p obj array := by
  simp only [checkLocal, checkSignature, readLocalKey shape bytes,
    readItem shorter (by rw [List.length_dropLast]; omega), readItem stack.head (by omega),
    readItem stack.tail.head (keyFits shape), last]

end BtcLean.Impl.ISA.Core.Legacy.Readback
