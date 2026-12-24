import BtcLean.Impl.ISA.RV64.EcdsaSite

/-!
  # A Go byte slice in three RV64 registers

  The secp256k1 package takes the key, the signature and the digest as slices.
  This module states what the slice holds and that the call may read it.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- A slice in three registers holds these bytes, which the call may read. -/
structure Slice (P : Word → Prop) (m : Memory) (ptr len cap : Word) (bytes : List UInt8) :
    Prop where
  /-- The length. -/
  size : len = word bytes.length
  /-- The slice fits its capacity, which is a valid Go slice capacity. -/
  room : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63
  /-- The bytes may be read. -/
  span : Span P ptr bytes.length
  /-- The bytes. -/
  bytes : Stored ptr bytes m

end BtcLean.Impl.ISA.RV64.Ecdsa
