import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # The keys that reach a signature cache from an ECDSA check

  A cache entry stands for a BIP340 check when its key has 32 bytes and for an
  ECDSA check otherwise. The ECDSA callers in btcd parse the key first, and a
  SEC1 key has 33 or 65 bytes. So the cache never takes an ECDSA entry for a
  BIP340 one.

  Checked claims:
  * A key that parses as SEC1 does not have 32 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

/-- A key that the SEC1 parser accepts does not have 32 bytes. -/
theorem keyParses_length {key : List UInt8} (parses : keyParses key = true) :
    key.length ≠ 32 := by
  unfold keyParses at parses
  cases key with
  | nil => simp [Secp256k1.parseSec1] at parses
  | cons tag rest =>
    intro size
    simp only [List.length_cons] at size
    have rest32 : rest.length = 31 := by omega
    simp [Secp256k1.parseSec1, rest32] at parses

end BtcLean.Impl.ISA.Spend
