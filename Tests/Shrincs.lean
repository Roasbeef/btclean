import Tests.ShrincsVectors
/-!
  # SHRINCS known-answer checks at build time

  Cheap `#guard`s for the SHRINCS transcription: the RFC 4231 HMAC-SHA256
  vectors whose keys fit in one block (cases 1 to 5; cases 6 and 7 use
  131-byte keys, which the reference's `hmac_sha256` does not accept), the
  digit map, the address layout, and verification of one stateful signature
  from `reference_extra.csv` (row "b1 ctr 1") with altered copies rejected.
  The full vector files run in `Tests/ShrincsVectors.lean` under `lake test`.
-/

namespace Tests.Shrincs

open BtcLean BtcLean.Shrincs Tests.ShrincsVectors

set_option linter.hashCommand false

/-- The ASCII bytes of a string. -/
def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-- The bytes of a hexadecimal string, empty if it is malformed. -/
def hex (s : String) : List UInt8 := (ofHex? s).getD []

-- RFC 4231 test case 1.
#guard HmacSha256.hmacSha256 (List.replicate 20 0x0b) (ascii "Hi There") ==
  hex "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
-- RFC 4231 test case 2.
#guard HmacSha256.hmacSha256 (ascii "Jefe") (ascii "what do ya want for nothing?") ==
  hex "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
-- RFC 4231 test case 3.
#guard HmacSha256.hmacSha256 (List.replicate 20 0xaa) (List.replicate 50 0xdd) ==
  hex "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
-- RFC 4231 test case 4.
#guard HmacSha256.hmacSha256 ((List.range 25).map fun i => UInt8.ofNat (i + 1))
    (List.replicate 50 0xcd) ==
  hex "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
-- RFC 4231 test case 5, truncated to 128 bits.
#guard (HmacSha256.hmacSha256 (List.replicate 20 0x0c) (ascii "Test With Truncation")).take 16 ==
  hex "a3b6167473100ee06e0c796c2955552b"

-- `base_2b` reads big-endian digits and pads missing bits with zeros.
#guard base2b [0x12, 0x34] 4 4 == [1, 2, 3, 4]
#guard base2b [0x12, 0x34] 4 6 == [1, 2, 3, 4, 0, 0]
#guard base2b [0xff, 0xff, 0xff] 13 2 == [8191, 2047 * 4]
#guard base2b [] 9 0 == []

-- `int.to_bytes` and `int.from_bytes` are big-endian.
#guard toBytesBE 4 0x01020304 == [1, 2, 3, 4]
#guard fromBytesBE [1, 2, 3, 4] == 0x01020304

-- The WOTS-TW checksum of an all-zero message is 480, three digits 1, 14, 0.
#guard wotsTwMessageToIndexes (List.replicate 16 0) == List.replicate 32 0 ++ [1, 14, 0]
#guard wotsTwMessageToIndexes (List.replicate 16 0xff) == List.replicate 32 15 ++ [0, 0, 0]

-- The 22-byte address layout.
#guard (Address.wotsCPrf 7 0x0102 true 5 9).toBytes ==
  [7, 0, 0, 0, 0, 0, 0, 1, 2, 21, 1, 5, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]
#guard (Address.forsTree 1 2 3 4 5).toBytes ==
  [1, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5]

/-- The public key of the `reference_extra.csv` row "b1 ctr 1" (a balanced
FXMSS tree of depth 1). -/
def b1Pubkey : List UInt8 :=
  hex ("ee935e9483c3822cec8dd3783b4702dc7af35384a09d993f4d9e91b3e6ed5e08" ++
    "e045809f45c2519aec93a6e4ef7c8364")

/-- The signature of the row "b1 ctr 1" on the message `abc` with an empty
context: a stateful signature at leaf index 1, height 254. -/
def b1Signature : List UInt8 := hex (
  "fee4a475a401e925a0f466177bd314bc7601000b4aa604840dd4896bc67ab321599fab249601ba4d" ++
  "310c14e6df3acd81d4f2ba15337fd0481af574d000c6a394d479e625966ccbf27237d16eb29fbf9c" ++
  "ddca2f74683283a6ceb7410d1d5bf224860310b5aa4fe33278aeaf419d5fac728af9cb49f1242d8f" ++
  "5429b556931c43b814c925c0ea2348ce85de0877087dd5a261a7cf2728290a43be0f06fbb155c99e" ++
  "ab55ed01b8f6170b1a202cc17b57eb15c49c09810877cf5d5604fd9445dad7abd7d4421ea57871fe" ++
  "32dd3df8727b4db406621c0df14ab31da90e6cff22e187620c8bc8e632334842cae6e0e70537a678" ++
  "d31bcab3a2987514e83f7791196c86f383a44f2051045c28d6034df893ac37de7704e2e4a704d6e2" ++
  "39f4b9db9cbd3d3199ce8bc9a52b52a56fbcc2cc3bebf5edfa502604e663f3bd7d97f08bebc3c63a" ++
  "dabd5ea077bb686ab4fb2a5b1ec47c9724285473f039e3021450604357ae218bafa6ba0c1d657ed7" ++
  "ade171f38ba0250630419b32c6246b3d4ef263216666d1effa9f10f771d8057ab6ad79761535adcc" ++
  "00cc0a4f6ed374b6f77a6eb2a4f2e080ff1593d7d0aa5c13bba4aa0fd2964aeee5e15a60a2d2bfed" ++
  "07ff94e0578dc73a302112165b12170ebaf34305cc2cf9faeee8f765918c8445aa3dff97469dbe3c" ++
  "11ce386c894cad7cf5d767e6d5da32ee789b23be0dc9ed0a0e0922134b1bbe6a4b64478cc0015920" ++
  "52e652253855a5ed68265e9004f1e3a6190062babdaa5827702afda8")

#guard b1Signature.length == 548
#guard shrincsVerify (ascii "abc") b1Signature [] b1Pubkey
#guard !shrincsVerify (ascii "abd") b1Signature [] b1Pubkey
#guard !shrincsVerify (ascii "abc") b1Signature [0] b1Pubkey
#guard !shrincsVerify (ascii "abc") (flipBit b1Signature 300) [] b1Pubkey
#guard !shrincsVerify (ascii "abc") (b1Signature.take 547) [] b1Pubkey
#guard !shrincsVerify (ascii "abc") b1Signature [] (b1Pubkey.take 47)
#guard !shrincsVerify (ascii "abc") [] [] b1Pubkey
#guard !shrincsVerify (ascii "abc") [0xff] [] b1Pubkey
#guard !shrincsVerify (ascii "abc") b1Signature (List.replicate 256 0) b1Pubkey

end Tests.Shrincs
