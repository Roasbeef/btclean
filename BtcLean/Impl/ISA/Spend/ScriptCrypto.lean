import BtcLean.Impl.ISA.Spend.LegacyVerifier

/-!
  # The three slices at the ECDSA verification boundary

  The primitive consumes the actual memory at the call. Each target
  separately establishes its entry, ABI, lengths and framing.

  Checked claims:
  * Reading the key, DER prefix and digest yields the independent
    lax ECDSA check on those exact bytes.
  * The two earlier verifier fields and the independently recovered
    digest determine the same verdict at the later call.
-/

namespace BtcLean.Impl.ISA.Spend.ScriptCrypto

open BtcLean.Impl.Btcd.RiscV BtcLean.Secp256k1

variable {m old : Memory} {key keyLen der derLen hash hashLen base : Word}
  {pub sig digest : List UInt8} {verdict : Bool}

/-- Apply the clear-flags ECDSA primitive to the three incoming
slices. The method byte is outside the DER argument. -/
def verify (m : Memory) (key keyLen der derLen hash hashLen : Word) : Bool :=
  Ecdsa.verifyEncoded false (ShaReply.argument m key keyLen)
    (ShaReply.argument m der derLen) (ShaReply.argument m hash hashLen)

/-- When the call supplies these three byte strings the primitive
evaluates exactly the independent lax ECDSA rule on them. -/
theorem verify_reads
    (keyBytes : ShaReply.argument m key keyLen = pub)
    (derBytes : ShaReply.argument m der derLen = sig)
    (hashBytes : ShaReply.argument m hash hashLen = digest) :
    verify m key keyLen der derLen hash hashLen =
      Ecdsa.verifyEncoded false pub sig digest := by
  rw [verify, keyBytes, derBytes, hashBytes]

/-- The checked input slices can be reloaded at different addresses.
If they equal the verifier's original operands and digest then the
result agrees with its independent signature check. -/
theorem verify_agrees
    (keyBytes : ShaReply.argument m key keyLen = TxRead.slice old (base + 64))
    (derBytes : ShaReply.argument m der derLen = TxRead.slice old (base + 40))
    (hashBytes : ShaReply.argument m hash hashLen = (LegacyVerifier.digest old base).bytes)
    (expected : verdict = Ecdsa.verifyEncoded false (TxRead.slice old (base + 64))
      (TxRead.slice old (base + 40)) (LegacyVerifier.digest old base).bytes) :
    verify m key keyLen der derLen hash hashLen = verdict := by
  exact (verify_reads keyBytes derBytes hashBytes).trans expected.symm

end BtcLean.Impl.ISA.Spend.ScriptCrypto
