import BtcLean.Impl.ISA.Core.SecpObjects
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Impl.ISA.X86.CheckSigSecpHeld
import BtcLean.Impl.ISA.X86.CheckSigVerifyBlocks
import BtcLean.Impl.ISA.X86.SecpLibrary

/-!
  # A call of the x86-64 CPubKey::Verify

  The checker calls the function directly or through the function of the
  generic class. The two calls differ in the distance between the frame of the
  function and the frame of the checker.

  Checked claims:
  * The key, the digest and the vector lie on the stack outside the frame of
    the function. The signature lies outside the stack.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse (Faithful)

/-- The frame of the function with the stack below it. -/
def verifyRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 57344, 57520)

/-- The setting of one call. The frame starts at `sp`, and the return link is
`back`. The key is at `K`, the digest at `D` and the vector at `V`. -/
structure VerifyJob (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs sp back K D V data : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) (key digest body : List UInt8) : Prop where
  /-- The program. -/
  ses : Session p H lib S base fs
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The object layouts determine their values. -/
  faithful : Faithful encode sig
  /-- The first byte of the key fits its length. -/
  shape : Spend.HasKeyShape key
  /-- The frame. -/
  frame : StackFrame S 57344 176 sp
  /-- The return link is canonical. -/
  user : back.toNat < 2 ^ 47
  /-- It lies above the frame. -/
  link : readLE start (sp + 168#64) 8 = back
  /-- The key lies on the stack. -/
  keyStack : Part (K, key.length) S
  /-- It does not lie in the frame. -/
  keyAway : Apart (verifyRange sp) (K, key.length)
  /-- The bytes of the key. -/
  keyBytes : ShaReply.argument start K (word key.length) = key
  /-- The digest lies on the stack. -/
  digStack : Part (D, 32) S
  /-- It does not lie in the frame. -/
  digAway : Apart (verifyRange sp) (D, 32)
  /-- The bytes of the digest. -/
  dig : ShaReply.argument start D 32 = digest
  /-- The vector lies on the stack. -/
  vecStack : Part (V, 16) S
  /-- It does not lie in the frame. -/
  vecAway : Apart (verifyRange sp) (V, 16)
  /-- The start of the signature. -/
  first : readLE start V 8 = data
  /-- The end of the signature. -/
  last : readLE start (V + 8#64) 8 = data + word body.length
  /-- The signature is short. -/
  bound : body.length ≤ 520
  /-- The signature can be read. -/
  read : UserSpan p.readable data body.length
  /-- It does not lie on the stack. -/
  away : Apart S (data, body.length)
  /-- The bytes of the signature. -/
  bytes : ShaReply.argument start data (word body.length) = body

end BtcLean.Impl.ISA.X86.CheckSig
