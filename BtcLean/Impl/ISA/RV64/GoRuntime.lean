import BtcLean.Impl.ISA.FetchedRows
import BtcLean.Impl.ISA.GoBumpStrict
import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.LibraryPatch
import BtcLean.Impl.ISA.RV64.AtomicAdd
import BtcLean.Impl.ISA.RV64.GoConcat
import BtcLean.Impl.ISA.RV64.GoConcatFour
import BtcLean.Impl.ISA.RV64.GrowWords
import BtcLean.Impl.ISA.RV64.HashCalls
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls
import BtcLean.Impl.ISA.RV64.ProgramCalls
import BtcLean.Impl.ISA.RV64.ScriptHashServices
import BtcLean.Impl.ISA.RV64.SigHashesEnter
import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.ShaStreamSum
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.TaprootImages

/-!
  # A Go runtime for the spends of btcd on RV64

  The proofs of these spends assume contracts for the Go runtime and for a few
  library functions. This module defines one library of simple functions with
  the same entry points. The allocator is the bump allocator, the channel of
  small buffers is always empty, and the signature checks evaluate the
  specification. A second library runs the hash functions. The library also has
  the methods of two fetchers for spent outputs. For the signature cache of an
  engine it runs the atomic additions, and the map of that cache forgets every
  entry. No reply damages the records of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (tweaked)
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
  else if type = btcdRV64Bytes32TypeBase then 32
  else if type = btcdRV64Bytes8TypeBase then 8
  else if type = btcdRV64Bytes4TypeBase then 4
  else if type = btcdRV64TrueTypeBase then 1
  else if type = btcdRV64DigestTypeBase then 20
  else if type = btcdRV64ParsedSigTypeBase then 32
  else if type = btcdRV64EngineTypeBase then 440
  else if type = btcdRV64ScriptPairTypeBase then 48
  else if type = btcdRV64Bytes3TypeBase then 3
  else if type = btcdRV64TaprootContextTypeBase then 72
  else if type = SigHashes.hashesType.1 then 256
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

/-- The method of a fetcher that is itself the output it returns. This is no
function of the binary: the caller of NewEngine chooses its fetcher. -/
abbrev fetchBase : Word := 0x20000

/-- The method of a fetcher that knows all outputs that one transaction spends. Its
caller also chooses this fetcher. -/
abbrev searchBase : Word := 0x20002

/-- A fetcher for all inputs holds a pointer to the transaction and the records of
the spent outputs in the order of the inputs. It returns the record for the first
input with the outpoint at `key`, or nil. -/
def search (m : Memory) (obj key : Word) : Word :=
  let points := (Spend.TxRead.body m (readLE m obj 8)).inputs.val.map TxIn.prevout
  let k := points.idxOf (SigHashes.pointAt m key)
  if k < points.length then obj + 8 + word (32 * k) else 0

/-- Return the value for a key in a table of tag hashes with one group, or zeros. -/
def tagAt (s : State) (group : Word) (key : List UInt8) : State :=
  let found := (List.range 8).find? fun j => (s.mem (group + word j)).toNat < 0x80 ∧
    ShaReply.argument s.mem (readLE s.mem (group + word (8 + 48 * j)) 8)
      (readLE s.mem (group + word (8 + 48 * j + 8)) 8) = key
  match found with
  | some j => ret s (group + word (8 + 48 * j + 16)) 1 0 s.mem
  | none => ret s btcdRV64ZeroValue 0 0 s.mem

/-- Return a tweaked key. The parity and the error are in registers, and the key
is on the stack. -/
def tweak (s : State) : Option (Bool × List UInt8) → State
  | none => ret s 0 1 0 s.mem
  | some (odd, out) => ret s (bit odd) 0 0 (put s.mem (s.regs 2 + word 40) out)

/-- The bytes of a range. -/
def range (m : Memory) (a n : Word) : List (BitVec 8) :=
  (List.range n.toNat).map fun i => m (a + word i)

/-- The bytes of four joined strings. -/
def joinedFour (s : State) : List (BitVec 8) :=
  range s.mem (s.regs 11) (s.regs 12) ++ range s.mem (s.regs 13) (s.regs 14) ++
    range s.mem (s.regs 15) (s.regs 16) ++ range s.mem (s.regs 17) (s.regs 8)

/-- The functions of the Go runtime for channels, locks, maps and the write barrier whose replies
have no effect. -/
def quietEntries : List Word :=
  [btcdRV64SelectRecvBase, btcdRV64SelectSendBase, btcdRV64SemacquireReadBase,
    btcdRV64ReadUnlockSlowBase, btcdRV64RWMutexLockBase, btcdRV64RWMutexUnlockBase,
    btcdRV64MapDeleteBase, btcdRV64BarrierMoveBase]

/-- The number of bytes that a call allocates, and its reply. The hash functions and all other
addresses have no planned reply. -/
def plan (A : GoBump writerAssert) (s : State) : Option (Nat × State) :=
  let m := s.mem
  let arg (a n : Nat) := ShaReply.argument m (s.regs a) (s.regs n)
  let new (n : Nat) (second third : Word) (f : Nat → BitVec 8) :=
    some (n, ret s (A.top m) second third (A.take m n f))
  if s.pc = btcdRV64MemmoveBase then
    some (0, ret s 0 0 0 (LegacyBuffer.move m (s.regs 10) (s.regs 11) (s.regs 12)))
  else if s.pc = btcdRV64MakeSliceBase then
    new (width (s.regs 10) * (s.regs 12).toNat) 0 0 fun _ => 0
  else if s.pc = btcdRV64NewObjectBase then new (object (s.regs 10)) 0 0 fun _ => 0
  else if s.pc = btcdRV64ConvTBase then
    let free := skip (A.top m) (s.regs 2)
    some (free + 24, ret s (A.top m + word free) 0 0
      (A.take m (free + 24) fun i => m (s.regs 11 + word (i - free))))
  else if s.pc = btcdRV64GrowSliceBase then
    if s.regs 14 = btcdRV64ByteTypeBase then
      let cap := 8 * (((s.regs 11).toNat + 7) / 8)
      new cap (s.regs 11) (word cap) fun i => m (s.regs 10 + word i)
    else if s.regs 14 = btcdRV64IntTypeBase then
      let cap := (s.regs 11).toNat + (s.regs 12).toNat / 4
      new (8 * cap) (s.regs 11) (word cap) fun i => m (s.regs 10 + word i)
    else new (48 * (s.regs 12).toNat) (s.regs 11) (2 * s.regs 12) fun i => m (s.regs 10 + word i)
  else if s.pc = btcdRV64ConcatString2Base then
    new ((s.regs 12).toNat + (s.regs 14).toNat) 0 0 fun i =>
      if i < (s.regs 12).toNat then m (s.regs 11 + word i)
      else m (s.regs 13 + word (i - (s.regs 12).toNat))
  else if s.pc = btcdRV64Hash160Base then none
  else if s.pc = btcdRV64ShaWriteBase then none
  else if s.pc = btcdRV64ShaSumBase then none
  else if s.pc = btcdRV64Sha256Base then none
  else if s.pc = btcdRV64TypeAssertBase then some (0, ret s A.table 0 0 (A.settle m (A.used m)))
  else if s.pc = btcdRV64ECDSAPubKeyParsesBase then
    some (0, ret s (bit (keyParses (arg 10 11))) 0 0 m)
  else if s.pc = btcdRV64ECDSASignatureParsesBase then
    some (0, ret s (bit (signatureParses (arg 10 11))) 0 0 m)
  else if s.pc = btcdRV64ECDSAVerifyBase then
    some (0, ret s (bit (Secp256k1.Ecdsa.verifyEncoded false (arg 10 11) (arg 13 14)
      (arg 16 17))) 0 0 m)
  else if s.pc = btcdRV64ErrorsAsBase then
    some (0, ret s (bit (s.regs 10 = btcdRV64ErrorITabBase)) 0 0 m)
  else if s.pc = btcdRV64GrowSliceBufBase then
    some (0, ret s (s.regs 15) 25 32 (LegacyBuffer.move m (s.regs 15) (s.regs 10) 23))
  else if s.pc = btcdRV64MoveSliceNoScanBase then
    new 32 25 32 fun i => m (s.regs 11 + word i)
  else if s.pc = btcdRV64MemClearBase then
    some (0, ret s 0 0 0 (LegacyBuffer.clear m (s.regs 10) (s.regs 11)))
  else if s.pc = btcdRV64GoRecoverBase then some (0, ret s 0 0 0 m)
  else if s.pc = btcdRV64MapAccess2FastStrBase then
    some (0, tagAt s (readLE m (s.regs 11 + 16) 8) (arg 12 13))
  else if s.pc = btcdRV64SchnorrParsePubKeyBase then
    some (0, ret s 0 (bit (!Schnorr.keyParses (arg 10 11))) 0 m)
  else if s.pc = btcdRV64SchnorrSignatureParseBase then
    some (0, ret s (bit (!Schnorr.sigParses (arg 10 11))) 0 0 m)
  else if s.pc = btcdRV64SchnorrVerifyBase then
    some (0, ret s (bit (Secp256k1.Schnorr.verify (arg 10 11) (arg 16 17) (arg 13 14))) 0 0 m)
  else if s.pc = fetchBase then some (0, ret s (s.regs 10) 0 0 m)
  else if s.pc = btcdRV64BytesCompareBase then
    some (0, ret s (bit (!Script.Taproot.bytesLe (arg 10 11) (arg 13 14))) 0 0 m)
  else if s.pc = btcdRV64TaprootOutputKeyFromTweakBase then
    some (0, tweak s (tweaked (arg 10 11) (ShaReply.argument m (s.regs 2 + 8) 32)))
  else if s.pc = btcdRV64ConcatString4Base then
    new (fourSize s.regs) 0 0 fun i => (joinedFour s)[i]!
  else if s.pc = btcdRV64Ripemd160Base then none
  else if s.pc = btcdRV64Sha1SumBase then none
  else if s.pc = searchBase then
    some (0, ret s (search m (s.regs 10) (s.regs 2 + 8)) 0 0 m)
  else if s.pc = btcdRV64MapAccess2Base ∨ s.pc = btcdRV64MapAssignBase then
    some (0, ret s (word (A.low + 8 * A.size)) 0 0 m)
  else if s.pc = btcdRV64MapIterStartBase then
    some (0, ret s 0 0 0 (storeLE 8 m (s.regs 2 + 120) 0))
  else if s.pc = btcdRV64SigCacheExistsBase + 78 then some (0, added 31 5 6 s)
  else if s.pc = btcdRV64SigCacheExistsBase + 260 then some (0, added 31 6 5 s)
  else if s.pc ∈ quietEntries then some (0, ret s 0 0 0 m)
  else none

/-- The reply changes only writable bytes and records. The records are unchanged, or they hold
new valid values. -/
def Kept (p : Permissions) (A : GoBump writerAssert) (m out : Memory) : Prop :=
  (∀ x, ¬p.writable x → ¬A.Record x → out x = m x) ∧
    ((∀ x, A.Record x → out x = m x) ∨ A.Valid out)

/-- There is room for the reply, and it does not damage the records. -/
def Fits (p : Permissions) (A : GoBump writerAssert) (n : Nat) (s t : State) : Prop :=
  A.strict.charge n ≤ A.strict.room s.mem ∧ Kept p A s.mem t.mem

/-- The Go runtime with these replies. It is ready, and replies, only if there is a planned
reply and it fits. -/
noncomputable def runtime (p : Permissions) (A : GoBump writerAssert) : Library where
  ready s := ∃ n t, plan A s = some (n, t) ∧ Fits p A n s t
  reply s t := ∃ n, plan A s = some (n, t) ∧ Fits p A n s t

/-- The runtime together with the library `own` for the hash functions. -/
noncomputable def library (own : Library) (p : Permissions) (A : GoBump writerAssert) : Library :=
  .patch (fun s => plan A s = none) own (runtime p A)

end BtcLean.Impl.ISA.RV64.Runtime
