import BtcLean.Impl.ISA.RV64.ParseCallReply

/-!
  # The interface of the two RV64 parse calls

  btcd asks its secp256k1 package whether a public key and a signature parse
  before it builds a verifier. The instructions of that package stay outside
  the proof. This module states the condition of one such call and its result,
  at arbitrary addresses.

  Checked claims:
  * The interface names the bytes that the call may read, must leave alone and
    may write.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The library runs every admitted parse call to such a return. The key call
accepts the SEC1 encodings. The signature call accepts what the lax DER parser
reads as two scalars in range. -/
structure Parses (p : Permissions) (lib : Library) (H : GoHeap) (V : Service) : Prop where
  /-- The public key. -/
  key : ∀ (c : Call) (bytes : List UInt8) (s : State),
    ParseEntry p H V c (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses) bytes s →
      Served p lib (ParseReply H V c (Spend.keyParses bytes) s.mem) s
  /-- The signature without its hash type. -/
  signature : ∀ (c : Call) (bytes : List UInt8) (s : State),
    ParseEntry p H V c (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses) bytes s →
      Served p lib (ParseReply H V c (Spend.signatureParses bytes) s.mem) s

end BtcLean.Impl.ISA.RV64.Ecdsa
