import BtcLean.Crypto.Shrincs.Address
import BtcLean.Crypto.HmacSha256
/-!
  # SHRINCS tweaked hashes, PRFs and message hashes

  The primitive functions of the reference: the tweaked hashes `T_sl`,
  `T_sf`, `T_k`, `F`, `H` and `H_grind`, the secret-derivation `PRF`, the
  message hashes `H_msg_sl` and `H_msg_sf`, and the randomizer derivations
  `PRF_msg_sl` and `PRF_msg_sf`. Each is a single SHA-256 call (two for the
  message hashes, HMAC for the randomizers) over the same byte layout as the
  reference.

  The reference types the address argument of each tweaked hash with the
  subclasses it is called with (for example `F` takes a `WotsTwHash`,
  `WotsCHash` or `ForsTree`). Here the argument is any `Address`; every call
  site passes the subclass the reference names.

  The Python names `F` and `H` become `hashF` and `hashH`, since a one-letter
  upper-case name is not a Lean function name in this repository's style.

  Checked claims:
  - `hashF_length`, `hashH_length`, `tSl_length`, `tSf_length`, `tK_length`,
    `prf_length`, `hGrind_length`: each tweaked hash and the PRF return 16
    bytes.
  - `hMsgSl_length`, `hMsgSf_length`: each message hash returns 32 bytes.
-/

namespace BtcLean.Shrincs

open BtcLean.Sha256 (sha256 sha256_length)

/-- `T_sl(pk_seed, ADRS, M_l)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M_l)`, compressing WOTS-TW chain tips. -/
def tSl (pkSeed : List UInt8) (adrs : Address) (mL : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ mL)).take 16

/-- `T_sf(pk_seed, ADRS, M_l)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M_l)`, compressing WOTS+C chain tips. -/
def tSf (pkSeed : List UInt8) (adrs : Address) (mL : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ mL)).take 16

/-- `T_k(pk_seed, ADRS, M_k)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M_k)`, compressing FORS roots. -/
def tK (pkSeed : List UInt8) (adrs : Address) (mK : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ mK)).take 16

/-- `F(pk_seed, ADRS, M_1)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M_1)`, one chain step or FORS leaf hash. -/
def hashF (pkSeed : List UInt8) (adrs : Address) (m1 : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ m1)).take 16

/-- `H(pk_seed, ADRS, M_2)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M_2)`, a Merkle parent of two children. -/
def hashH (pkSeed : List UInt8) (adrs : Address) (m2 : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ m2)).take 16

/-- `H_grind(pk_seed, ADRS, digest, counter)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS[:10] ‖ digest ‖ 0^8 ‖ counter)`, with the
counter in two big-endian bytes. -/
def hGrind (pkSeed : List UInt8) (adrs : Address) (digest : List UInt8) (counter : Nat) :
    List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes.take 10 ++ digest ++ zeros 8
    ++ toBytesBE 2 counter)).take 16

/-- `PRF(pk_seed, sk_seed, ADRS)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ sk_seed)`, a secret chain start or FORS
preimage. -/
def prf (pkSeed skSeed : List UInt8) (adrs : Address) : List UInt8 :=
  (sha256 (pkSeed ++ zeros 48 ++ adrs.toBytes ++ skSeed)).take 16

/-- `H_msg_sl(R, pk_seed, sl_root, M)`:
`sha256(R ‖ pk_seed ‖ sha256(R ‖ pk_seed ‖ sl_root ‖ M) ‖ 0^4)`. -/
def hMsgSl (r pkSeed slRoot m : List UInt8) : List UInt8 :=
  sha256 (r ++ pkSeed ++ sha256 (r ++ pkSeed ++ slRoot ++ m) ++ zeros 4)

/-- `H_msg_sf(R, pk_seed, sf_root, leaf_height, leaf_index, M)`: with
`leaf = leaf_height ‖ leaf_index` in one and eight big-endian bytes,
`sha256(R ‖ pk_seed ‖ sha256(R ‖ pk_seed ‖ sf_root ‖ leaf ‖ M) ‖ leaf)`. -/
def hMsgSf (r pkSeed sfRoot : List UInt8) (leafHeight leafIndex : Nat) (m : List UInt8) :
    List UInt8 :=
  let leaf := toBytesBE 1 leafHeight ++ toBytesBE 8 leafIndex
  sha256 (r ++ pkSeed ++ sha256 (r ++ pkSeed ++ sfRoot ++ leaf ++ m) ++ leaf)

/-- `PRF_msg_sl(sk_prf, opt_rand, M)`: the first 16 bytes of
`hmac_sha256(sk_prf, opt_rand ‖ M)`. -/
def prfMsgSl (skPrf optRand m : List UInt8) : List UInt8 :=
  (HmacSha256.hmacSha256 skPrf (optRand ++ m)).take 16

/-- `PRF_msg_sf(sk_prf, pk_seed, leaf_height, leaf_index, M)`: the first 16
bytes of `hmac_sha256(sk_prf ‖ 0xFF^48, pk_seed ‖ leaf ‖ M)`, with `leaf` as
in `hMsgSf`. -/
def prfMsgSf (skPrf pkSeed : List UInt8) (leafHeight leafIndex : Nat) (m : List UInt8) :
    List UInt8 :=
  let leaf := toBytesBE 1 leafHeight ++ toBytesBE 8 leafIndex
  (HmacSha256.hmacSha256 (skPrf ++ replicate 0xFF 48) (pkSeed ++ leaf ++ m)).take 16

/-- `T_sl` returns 16 bytes. -/
@[simp] theorem tSl_length (pkSeed : List UInt8) (adrs : Address) (m : List UInt8) :
    (tSl pkSeed adrs m).length = 16 := by simp [tSl, sha256_length]
/-- `T_sf` returns 16 bytes. -/
@[simp] theorem tSf_length (pkSeed : List UInt8) (adrs : Address) (m : List UInt8) :
    (tSf pkSeed adrs m).length = 16 := by simp [tSf, sha256_length]
/-- `T_k` returns 16 bytes. -/
@[simp] theorem tK_length (pkSeed : List UInt8) (adrs : Address) (m : List UInt8) :
    (tK pkSeed adrs m).length = 16 := by simp [tK, sha256_length]
/-- `F` returns 16 bytes. -/
@[simp] theorem hashF_length (pkSeed : List UInt8) (adrs : Address) (m : List UInt8) :
    (hashF pkSeed adrs m).length = 16 := by simp [hashF, sha256_length]
/-- `H` returns 16 bytes. -/
@[simp] theorem hashH_length (pkSeed : List UInt8) (adrs : Address) (m : List UInt8) :
    (hashH pkSeed adrs m).length = 16 := by simp [hashH, sha256_length]
/-- `H_grind` returns 16 bytes. -/
@[simp] theorem hGrind_length (pkSeed : List UInt8) (adrs : Address) (d : List UInt8)
    (counter : Nat) : (hGrind pkSeed adrs d counter).length = 16 := by
  simp [hGrind, sha256_length]
/-- `PRF` returns 16 bytes. -/
@[simp] theorem prf_length (pkSeed skSeed : List UInt8) (adrs : Address) :
    (prf pkSeed skSeed adrs).length = 16 := by simp [prf, sha256_length]
/-- `H_msg_sl` returns 32 bytes. -/
@[simp] theorem hMsgSl_length (r pkSeed slRoot m : List UInt8) :
    (hMsgSl r pkSeed slRoot m).length = 32 := sha256_length _
/-- `H_msg_sf` returns 32 bytes. -/
@[simp] theorem hMsgSf_length (r pkSeed sfRoot : List UInt8) (h i : Nat) (m : List UInt8) :
    (hMsgSf r pkSeed sfRoot h i m).length = 32 := sha256_length _
/-- `PRF_msg_sl` returns 16 bytes. -/
@[simp] theorem prfMsgSl_length (skPrf optRand m : List UInt8) :
    (prfMsgSl skPrf optRand m).length = 16 := by
  simp [prfMsgSl, HmacSha256.hmacSha256_length]
/-- `PRF_msg_sf` returns 16 bytes. -/
@[simp] theorem prfMsgSf_length (skPrf pkSeed : List UInt8) (h i : Nat) (m : List UInt8) :
    (prfMsgSf skPrf pkSeed h i m).length = 16 := by
  simp [prfMsgSf, HmacSha256.hmacSha256_length]

end BtcLean.Shrincs
