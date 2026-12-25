import BtcLean.Impl.ISA.RV64.CoreLaxParse
import BtcLean.Impl.ISA.RV64.CoreVerifyFrame

/-!
  # The record `VerifyJob`

  The fixed facts of one call. The key is at `K`, the digest at `D` and the
  vector with the signature at `V`.

  Checked claims: none. The module only states the type for `CoreVerify`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)
open X86 (Slots Slots.changes)
open X86.CheckSig (KeyTag)

/-- The frame of the function with the stack below it. -/
def verifyRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 50176, 50176 + 192)

/-- The same range without the saved registers. -/
def verifyLow (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 50176, 50176 + 136)

/-- The fixed facts of one call. The key is at `K`, the digest at `D` and
the vector with the signature at `V`. -/
structure VerifyJob (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell sp back K D V data : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) (key digest body : List UInt8) : Prop where
  /-- The program. -/
  ses : Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The object layouts determine their values. -/
  faithful : Faithful encode sig
  /-- The frame. -/
  frame : StackFrame S 50176 192 sp
  /-- The return address. -/
  even : back.toNat % 2 = 0
  /-- The first byte of the key fits its length. -/
  shape : Spend.HasKeyShape key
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
  /-- It is aligned for loads. -/
  vecEven : V.toNat % 8 = 0
  /-- It does not lie in the frame. -/
  vecAway : Apart (verifyRange sp) (V, 16)
  /-- The start of the signature. -/
  first : readLE start V 8 = data
  /-- The end of the signature. -/
  last : readLE start (V + 8#64) 8 = data + word body.length
  /-- The signature is short. -/
  bound : body.length < 2 ^ 31
  /-- The signature can be read. -/
  read : Span p.readable data body.length
  /-- It does not lie on the stack. -/
  away : Apart S (data, body.length)
  /-- The bytes of the signature. -/
  bytes : ShaReply.argument start data (word body.length) = body

end BtcLean.Impl.ISA.RV64.CoreSpend
