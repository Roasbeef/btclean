import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.EcdsaCall
import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.RV64.RemovalSite

/-!
  # The addresses of one RV64 base signature check

  The Verify method of btcd's base verifier reads its receiver, the script
  engine and three byte slices. This module names their addresses, the stack
  area and the linked code of one call.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The addresses and the index of one call. -/
structure Call where
  /-- The base of the 160-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The base verifier. -/
  ptr : Word
  /-- The script engine. -/
  vm : Word
  /-- The first byte of the script code. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the signature. -/
  sig : Word
  /-- The first byte of the signature without its hash type. -/
  der : Word
  /-- The capacity of that slice. -/
  derCap : Nat
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Nat
  /-- The signed input. -/
  index : Nat

/-- The stack area of the call. The hash routine needs 240 bytes for its
frame, and the depth covers the hash and the ECDSA call below it. -/
def Call.area (c : Call) (S V : Service) : StackArea := ⟨c.sp, 240 + S.depth + V.depth, 176⟩

/-- All linked code of the call. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify)] ++ (Removal.texts ++ Legacy.texts)

end BtcLean.Impl.ISA.RV64.BaseVerify
