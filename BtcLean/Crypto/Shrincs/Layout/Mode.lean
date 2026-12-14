import BtcLean.Crypto.Shrincs.Bytes
import BtcLean.Crypto.HmacSha256
/-!
  # Keys with one signing path disabled

  A SHRINCS public key is `pk_seed ‖ sl_root ‖ sf_root`. Each path checks its
  signature against one root and binds the other into the signed message
  as plain bytes, so the verifier never checks that the other root belongs
  to a real tree. btcd's `shrincs` package (`mode.go`) uses that to make
  keys with one path switched off: the switched-off path's root is sixteen
  zero bytes, which no known tree reaches. The reference has no such keys.
  `Mode` transcribes btcd's `Mode`.

  A one-sided key derives its `sk_seed` from the seed's first 16 bytes
  under a tag (`modeSkSeed`), so that it shares no secret tree with a key of
  another mode made from the same seed. An ordinary key uses those bytes
  unchanged, as the reference does.

  That a disabled path accepts no signature is argued in `mode.go` from the
  hash (a path would have to hash to the fixed 16-byte value), and is not
  proved here.
-/

namespace BtcLean.Shrincs

/-- Which signing paths a key can use: btcd's `Mode`. -/
inductive Mode where
  /-- `ModeBoth`: an ordinary key. -/
  | both
  /-- `ModeStatefulOnly`: the stateless root is the disabled root. -/
  | statefulOnly
  /-- `ModeStatelessOnly`: the stateful root is the disabled root. -/
  | statelessOnly
  deriving DecidableEq, Repr

namespace Mode

/-- btcd's `disabledRoot`: sixteen zero bytes. -/
def disabledRoot : List UInt8 := zeros 16

/-- btcd's `modeSeed`: the `sk_seed` a key of this mode uses, from the seed's
first 16 bytes. A one-sided key takes the first 16 bytes of an HMAC of a tag
under those bytes. -/
def skSeed (mode : Mode) (seed16 : List UInt8) : List UInt8 :=
  match mode with
  | both => seed16
  | statefulOnly =>
    (HmacSha256.hmacSha256 seed16 "SHRINCS/stateful-only/sk_seed".toUTF8.toList).take 16
  | statelessOnly =>
    (HmacSha256.hmacSha256 seed16 "SHRINCS/stateless-only/sk_seed".toUTF8.toList).take 16

/-- A key of this mode signs on the stateful path. -/
def stateful : Mode → Bool
  | statelessOnly => false
  | _ => true

/-- A key of this mode signs on the stateless path. -/
def stateless : Mode → Bool
  | statefulOnly => false
  | _ => true

/-- The `sk_seed` of a key is 16 bytes when the seed's first 16 bytes are. -/
theorem skSeed_length (mode : Mode) {seed16 : List UInt8} (h : seed16.length = 16) :
    (mode.skSeed seed16).length = 16 := by
  cases mode <;> simp [skSeed, h, HmacSha256.hmacSha256_length]

end Mode

end BtcLean.Shrincs
