import BtcLean.Impl.ISA.GoBumpStrict
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls
import BtcLean.Impl.ISA.RV64.ScriptHashServices
import BtcLean.Impl.ISA.RV64.GoConcat
import BtcLean.Impl.ISA.ShaStreamSum

/-!
  # A Go runtime for a P2SH spend on RV64

  The proof of a P2SH spend assumes contracts for the Go runtime and for a few
  library functions. This module defines one library of simple functions with
  the same entry points. The allocator is the bump allocator, the channel of
  small buffers is always empty, and the cryptographic calls evaluate the
  specification.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The size of an element for its type descriptor. -/
def width (type : Word) : Nat :=
  if type = btcdRV64ByteTypeBase then 1
  else if type = btcdRV64TxInPointerTypeBase then 8
  else if type = btcdRV64TxOutPointerTypeBase then 8
  else if type = btcdRV64ParsedSigPointerTypeBase then 8
  else if type = btcdRV64TxInTypeBase then 96
  else if type = btcdRV64TxOutTypeBase then 32
  else 24

/-- The size of an object for its type descriptor. -/
def object (type : Word) : Nat :=
  if type = btcdRV64ShaDigestTypeBase then 120
  else if type = btcdRV64TaprootOptionsTypeBase then 64
  else if type = btcdRV64BufferTypeBase then 40
  else if type = btcdRV64AnnexClosureTypeBase then 32
  else if type = btcdRV64VersionClosureTypeBase then 40
  else if type = btcdRV64TaprootVerifierTypeBase then 160
  else if type = btcdRV64SingleTypeBase then 32
  else if type = btcdRV64Bytes8TypeBase then 8
  else if type = btcdRV64Bytes4TypeBase then 4
  else if type = btcdRV64TrueTypeBase then 1
  else if type = btcdRV64DigestTypeBase then 20
  else if type = btcdRV64ParsedSigTypeBase then 32
  else if type = btcdRV64EngineTypeBase then 440
  else if type = btcdRV64ScriptPairTypeBase then 48
  else 24

/-- Return three words to the caller. -/
def ret (s : State) (first second third : Word) (m : Memory) : State :=
  ⟨s.regs 1, fun j => if j = 10 then first else if j = 11 then second else if j = 12 then third
    else s.regs j, m⟩

/-- A Go Boolean in a register. -/
def bit (b : Bool) : Word := if b then 1 else 0

/-- Write a list of bytes. -/
def put (m : Memory) (a : Word) (bytes : List UInt8) : Memory := fun x =>
  if (x - a).toNat < bytes.length then (bytes.getD (x - a).toNat 0).toBitVec else m x

/-- The number of bytes that the allocator leaves free below a new box. The box
must miss the 296 bytes from the stack pointer `sp`. This is only a restriction
if the stack pointer lies inside the arena. -/
def skip (top sp : Word) : Nat :=
  if top.toNat + 24 ≤ sp.toNat ∨ sp.toNat + 296 ≤ top.toNat then 0 else 320

/-- The number of bytes that a call allocates, and its reply. -/
def plan (A : GoBump writerAssert) (s : State) : Nat × State :=
  let m := s.mem
  let arg (a n : Nat) := ShaReply.argument m (s.regs a) (s.regs n)
  let new (n : Nat) (second third : Word) (f : Nat → BitVec 8) :=
    (n, ret s (A.top m) second third (A.take m n f))
  if s.pc = btcdRV64MemmoveBase then
    (0, ret s 0 0 0 (LegacyBuffer.move m (s.regs 10) (s.regs 11) (s.regs 12)))
  else if s.pc = btcdRV64MakeSliceBase then
    new (width (s.regs 10) * (s.regs 12).toNat) 0 0 fun _ => 0
  else if s.pc = btcdRV64NewObjectBase then new (object (s.regs 10)) 0 0 fun _ => 0
  else if s.pc = btcdRV64ConvTBase then
    let free := skip (A.top m) (s.regs 2)
    (free + 24, ret s (A.top m + word free) 0 0
      (A.take m (free + 24) fun i => m (s.regs 11 + word (i - free))))
  else if s.pc = btcdRV64GrowSliceBase then new 96 3 4 fun i => m (s.regs 10 + word i)
  else if s.pc = btcdRV64ConcatString2Base then
    new ((s.regs 12).toNat + (s.regs 14).toNat) 0 0 fun i =>
      if i < (s.regs 12).toNat then m (s.regs 11 + word i)
      else m (s.regs 13 + word (i - (s.regs 12).toNat))
  else if s.pc = btcdRV64Hash160Base then
    (0, ret s 0 0 0 (put m (s.regs 2 + word 8) (Hash160.hash160 (arg 10 11))))
  else if s.pc = btcdRV64ShaWriteBase then
    (0, ret s (s.regs 12) 0 0 (ShaStream.write m (s.regs 10) (s.regs 11) (s.regs 12)))
  else if s.pc = btcdRV64ShaSumBase then
    new 32 32 32 fun i => (ShaStream.finish m (s.regs 10))[i]!.toBitVec
  else if s.pc = btcdRV64Sha256Base then
    (0, ret s 0 0 0 (ShaReply.write m (s.regs 10) (s.regs 11) (s.regs 2 + 8)))
  else if s.pc = btcdRV64TypeAssertBase then (0, ret s A.table 0 0 (A.settle m (A.used m)))
  else if s.pc = btcdRV64ECDSAPubKeyParsesBase then (0, ret s (bit (keyParses (arg 10 11))) 0 0 m)
  else if s.pc = btcdRV64ECDSASignatureParsesBase then
    (0, ret s (bit (signatureParses (arg 10 11))) 0 0 m)
  else if s.pc = btcdRV64ECDSAVerifyBase then
    (0, ret s (bit (Secp256k1.Ecdsa.verifyEncoded false (arg 10 11) (arg 13 14) (arg 16 17))) 0 0 m)
  else if s.pc = btcdRV64ErrorsAsBase then
    (0, ret s (bit (s.regs 10 = btcdRV64ErrorITabBase)) 0 0 m)
  else (0, ret s 0 0 0 m)

/-- The library with these replies. It is ready, and replies, only if there is
room. -/
def library (A : GoBump writerAssert) : Library where
  ready s := A.strict.charge (plan A s).1 ≤ A.strict.room s.mem
  reply s t := t = (plan A s).2 ∧ A.strict.charge (plan A s).1 ≤ A.strict.room s.mem

end BtcLean.Impl.ISA.RV64.Runtime
