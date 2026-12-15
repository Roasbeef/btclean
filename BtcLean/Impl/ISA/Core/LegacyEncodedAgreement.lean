import BtcLean.Impl.ISA.Core.LegacyEncodedKeyHash
import BtcLean.Impl.ISA.Spend.LegacyVerifier

/-!
  # Comparing the two legacy signature-checker layouts

  The Go receiver stores the full signature, a separate DER slice
  and the hash type. Core's original vector includes the final
  hash-type byte. The two functional readers operate on independent
  memories representing the same input and processed program.

  Checked claims:
  * Both layouts supply identical transaction bodies and script code.
  * The final signature byte in Core selects the btcd receiver's digest.
  * The expected ECDSA calls give the same Boolean.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.Spend

variable {m go : Memory} {p obj ptr stop amount array signPtr keyPtr base : Word}
  {tx : Tx} {i : Nat} {hash sig pub : List UInt8} {method : UInt8}

/-- Both transaction readers recover identical bodies. The represented
Core script object has the bytes selected by btcd's signature deletion. -/
theorem sameInputs (btcd : LegacyVerifier.At go base tx.body i hash sig pub method)
    (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body) (size : hash.length = 20)
    (storage : Storage m obj ptr (keyHashCode hash sig).length)
    (data : ScriptRange m ptr stop (keyHashCode hash sig)) :
    body m (readLE m (p + 8) 8) = TxRead.body go (readLE go (base + 8) 8 + 8) ∧
      (script m obj).code.val = LegacyVerifier.scriptCode go base := by
  have code := readScript (s := Spend.LegacyInputs.keyHashScript hash sig size) storage data
  rw [args.txPtr, readBody view limits, TxRead.readBody btcd.transaction, btcd.code size, code]
  exact ⟨rfl, rfl⟩

/-- The Core signature vector selects the btcd verifier's digest
by its last byte, including for exceptional SINGLE. -/
theorem sameDigest (btcd : LegacyVerifier.At go base tx.body i hash sig pub method)
    (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body) (size : hash.length = 20)
    (storage : Storage m obj ptr (keyHashCode hash sig).length)
    (data : ScriptRange m ptr stop (keyHashCode hash sig))
    (stack : StackItems.Contents m array [(signPtr, sig), (keyPtr, pub)])
    (bound : sig.length ≤ 520) :
    (item m array).getLast? = some method ∧
      signingHash (signingBytes m p obj method.toUInt32) = LegacyVerifier.digest go base := by
  rw [readItem stack.head (by omega), btcd.digest size,
    keyHashDigest args view limits btcd.transaction.valid size storage data]
  exact ⟨btcd.last, rfl⟩

/-- Computing the legacy signature test from the two Core stack
vectors gives the test on btcd's public-key and DER slices. -/
theorem sameSignatureTest (btcd : LegacyVerifier.At go base tx.body i hash sig pub method)
    (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body) (size : hash.length = 20)
    (storage : Storage m obj ptr (keyHashCode hash sig).length)
    (data : ScriptRange m ptr stop (keyHashCode hash sig))
    (stack : StackItems.Contents m array [(signPtr, sig), (keyPtr, pub)])
    (sigBound : sig.length ≤ 520) (keyBound : pub.length ≤ 520) :
    checkSignature m p obj array = Ecdsa.verifyEncoded false (TxRead.slice go (base + 64))
      (TxRead.slice go (base + 40)) (LegacyVerifier.digest go base).bytes := by
  obtain ⟨last, hashEq⟩ := sameDigest btcd args view limits size storage data stack sigBound
  simp only [checkSignature, last]
  simp only [hashEq, btcd.key, btcd.encoding, readItem stack.tail.head (by omega),
    readItem stack.head (by omega)]

end BtcLean.Impl.ISA.Core.Legacy.Readback
