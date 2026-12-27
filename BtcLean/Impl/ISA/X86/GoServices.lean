import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.GoBumpAlloc
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.ShaStreamSum
import BtcLean.Impl.ISA.SigHashesImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.AtomicAdd
import BtcLean.Impl.ISA.X86.OpCheckSigCalls

/-!
  # A Go runtime that meets the x86-64 contracts

  The proofs of btcd's CHECKSIG opcode and of its P2SH spends assume contracts
  for the Go runtime and for a few library functions. This module defines one
  library of simple functions with the same entry points. The allocator is the
  bump allocator, the channel of small buffers is always empty, and the
  cryptographic calls evaluate the specification.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (message word)

/-- The size of an element for its type descriptor. -/
def width (type : Word) : Nat :=
  if type = btcdAMD64ByteTypeBase then 1
  else if type = btcdAMD64ByteSliceTypeBase then 24
  else if type = btcdAMD64TxInPointerTypeBase then 8
  else if type = btcdAMD64TxOutPointerTypeBase then 8
  else if type = btcdAMD64TxInTypeBase then 96
  else if type = btcdAMD64ParsedSigPointerTypeBase then 8
  else 32

/-- The size of an object for its type descriptor. -/
def object (type : Word) : Nat :=
  if type = btcdAMD64ShaDigestTypeBase then 120
  else if type = btcdAMD64TaprootOptionsTypeBase then 64
  else if type = btcdAMD64BufferTypeBase then 40
  else if type = btcdAMD64AnnexClosureTypeBase then 32
  else if type = btcdAMD64VersionClosureTypeBase then 40
  else if type = btcdAMD64TaprootVerifierTypeBase then 160
  else if type = btcdAMD64SingleTypeBase then 32
  else if type = btcdAMD64DigestTypeBase then 20
  else if type = btcdAMD64Bytes8TypeBase then 8
  else if type = btcdAMD64Bytes4TypeBase then 4
  else if type = btcdAMD64TrueTypeBase then 1
  else if type = btcdAMD64ParsedSigTypeBase then 32
  else if type = btcdAMD64TaprootContextTypeBase then 72
  else if type = btcdAMD64EngineTypeBase then 440
  else if type = btcdAMD64ScriptPairTypeBase then 48
  else if type = btcdAMD64SigHashesTypeBase then 256
  else 24

/-- The width of each element type. -/
theorem width_eq (k : GoElement) : width k.base = k.width := by cases k <;> decide

/-- The size of each object type. -/
theorem object_eq (k : GoType) : object k.base = k.size := by cases k <;> decide

/-- Return three words to the caller. -/
def ret (s : State) (first second third : Word) (m : Memory) : State :=
  ⟨readLE s.mem (s.regs 4) 8, fun j =>
    if j = 0 then first else if j = 3 then second else if j = 1 then third
    else if j = 4 then s.regs 4 + 8 else s.regs j, s.flags, m, s.fsBase⟩

/-- A Go Boolean in a register. -/
def bit (b : Bool) : Word := if b then 1 else 0

/-- The number of bytes that the allocator leaves free below a new box. The box
must miss the 296 bytes from the stack pointer `sp`. This is only a restriction
if the stack pointer lies inside the arena. -/
def skip (top sp : Word) : Nat :=
  if top.toNat + 24 ≤ sp.toNat ∨ sp.toNat + 296 ≤ top.toNat then 0 else 320

/-- Write a list of bytes to memory. -/
def lay (m : Memory) (a : Word) (bytes : List UInt8) : Memory := fun x =>
  if (x - a).toNat < bytes.length then (bytes.getD (x - a).toNat 0).toBitVec else m x

/-- The entry of the method FetchPrevOutput of the model. No linked code is there. -/
def fetchAt : Word := 0x300000

/-- The entry of the method FetchPrevOutput of a fetcher that knows all spent outputs. No linked
code is there either. -/
def searchAt : Word := 0x300010

/-- A fetcher for all inputs holds a pointer to the transaction and the records of the spent
outputs in the order of the inputs. It returns the record for the first input with the outpoint
at `key`, or nil. -/
def search (m : Memory) (obj key : Word) : Word :=
  let points := (Spend.TxRead.body m (readLE m obj 8)).inputs.val.map TxIn.prevout
  let k := points.idxOf (Spend.TxRead.input m key).prevout
  if k < points.length then obj + 8 + word (32 * k) else 0

/-- The buffer for the message of an error. It lies above the arena of the model. -/
def joinAt : Word := 0x798000000000

/-- The place that the map of a signature cache returns. It lies in the range
that the example keeps for the cache. -/
def slotAt : Word := 0x7f1000000000

/-- The reply to a call. For a longer array of bytes the runtime copies the old
bytes, and the new array has no more room than requested. It appends one entry of 24
bytes to a full list, and it doubles the capacity. The object of the fetcher is the
output record that its method returns. A fetcher for all inputs looks for the outpoint. All
messages use the same buffer, because the program needs only one of them. The two atomic
additions of a signature cache are served on a machine with one goroutine. The lock of the cache
is always free. Its map finds nothing and forgets every entry: a lookup and an assignment
return the same place, and an iteration ends at once. -/
def next (A : GoBump writerAssert) (s : State) : State :=
  let m := s.mem
  let arg (a n : Nat) := ShaReply.argument m (s.regs a) (s.regs n)
  let new (n : Nat) (f : Nat → BitVec 8) := ret s (A.top m) (word n) (word n) (A.take m n f)
  if s.pc = btcdAMD64MemmoveBase then
    ret s 0 0 0 (LegacyBuffer.move m (s.regs 0) (s.regs 3) (s.regs 1))
  else if s.pc = btcdAMD64MemEqualBase then ret s (bit (arg 0 1 = arg 3 1)) 0 0 m
  else if s.pc = btcdAMD64MakeSliceBase then
    new (width (s.regs 0) * (s.regs 1).toNat) fun _ => 0
  else if s.pc = btcdAMD64NewObjectBase then new (object (s.regs 0)) fun _ => 0
  else if s.pc = btcdAMD64ConvTBase then
    let free := skip (A.top m) (s.regs 4)
    ret s (A.top m + word free) 0 0
      (A.take m (free + 24) fun i => m (s.regs 3 + word (i - free)))
  else if s.pc = btcdAMD64ShaWriteBase then
    ret s (s.regs 1) 0 0 (ShaStream.write m (s.regs 0) (s.regs 3) (s.regs 1))
  else if s.pc = btcdAMD64ShaSumBase then
    new 32 fun i => (ShaStream.finish m (s.regs 0))[i]!.toBitVec
  else if s.pc = btcdAMD64Sha256Base then
    ret s 0 0 0 (ShaReply.write m (s.regs 0) (s.regs 3) (s.regs 4 + 8))
  else if s.pc = btcdAMD64TypeAssertBase then ret s A.table 0 0 (A.settle m (A.used m))
  else if s.pc = btcdAMD64ECDSAPubKeyParsesBase then ret s (bit (keyParses (arg 0 3))) 0 0 m
  else if s.pc = btcdAMD64ECDSASignatureParsesBase then
    ret s (bit (signatureParses (arg 0 3))) 0 0 m
  else if s.pc = btcdAMD64ECDSAVerifyBase then
    ret s (bit (Secp256k1.Ecdsa.verifyEncoded false (arg 0 3) (arg 7 6) (arg 9 10))) 0 0 m
  else if s.pc = btcdAMD64ErrorsAsBase then
    ret s (bit (s.regs 0 = btcdAMD64ErrorITabBase)) 0 0 m
  else if s.pc = btcdAMD64GrowSliceBase then
    if s.regs 6 = btcdAMD64ByteTypeBase then
      new (s.regs 3).toNat fun i =>
        if i < (s.regs 3 - s.regs 7).toNat then m (s.regs 0 + word i) else 0
    else ret s (A.top m) (s.regs 3) (2 * s.regs 1)
      (A.take m (48 * (s.regs 1).toNat) fun i => m (s.regs 0 + word i))
  else if s.pc = btcdAMD64ConcatString2Base then
    let left := (s.regs 1).toNat
    new (left + (s.regs 6).toNat) fun i =>
      if i < left then m (s.regs 3 + word i) else m (s.regs 7 + word (i - left))
  else if s.pc = btcdAMD64Hash160Base then
    ret s 0 0 0 (lay m (s.regs 4 + 8) (Hash160.hash160 (arg 0 3)))
  else if s.pc = fetchAt then ret s (s.regs 0) 0 0 m
  else if s.pc = btcdAMD64ConcatString4Base then
    let bytes := message m [(s.regs 3, s.regs 1), (s.regs 7, s.regs 6), (s.regs 8, s.regs 9),
      (s.regs 10, s.regs 11)]
    ret s joinAt (word bytes.length) 0 fun x =>
      if (x - joinAt).toNat < bytes.length then bytes.getD (x - joinAt).toNat 0 else m x
  else if s.pc = searchAt then ret s (search m (s.regs 0) (s.regs 4 + 8)) 0 0 m
  else if s.pc = btcdAMD64SigCacheExistsBase + 69 ∨ s.pc = btcdAMD64SigCacheExistsBase + 224 then
    added s
  else if s.pc = btcdAMD64MapAccess2Base ∨ s.pc = btcdAMD64MapAssignBase then
    ret s slotAt 0 0 m
  else if s.pc = btcdAMD64MapIterStartBase then ret s 0 0 0 (storeLE 8 m (s.regs 4 + 120) 0)
  else ret s 0 0 0 m

/-- The library with this reply. It serves each call. -/
def library (A : GoBump writerAssert) : Library := ⟨fun _ => True, fun s t => t = next A s⟩

end BtcLean.Impl.ISA.X86.Services
