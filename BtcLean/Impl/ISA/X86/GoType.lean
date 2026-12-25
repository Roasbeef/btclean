import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The Go allocation of a fixed-size object on x86-64

  The signature hashes ask runtime.newobject for a SHA-256 digest, for
  byte arrays of four sizes, for a buffer and for the options of the BIP341
  hash. The Taproot verifiers ask for their own record and for the closures that
  hold an annex or the BIP342 extension. OP_HASH160 asks for an array of 20
  bytes, opcodeCheckMultiSig for a record of each signature, and
  verifyWitnessProgram for the Taproot data of the engine. The contract covers
  all these types. The new object is zero, and no byte of it was in use before.

  Checked claims:
  * Each linked descriptor states the size that the contract uses.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The types that the signature hashes and the opcodes allocate. -/
inductive GoType where
  /-- The SHA-256 digest. -/
  | digest
  /-- The options of the BIP341 signature hash. -/
  | options
  /-- A buffer of the package bytes. -/
  | buffer
  /-- The closure that holds an annex. -/
  | annex
  /-- The closure that holds the BIP342 extension. -/
  | version
  /-- The verifier of a Taproot signature. -/
  | verifier
  /-- An array of 32 bytes. -/
  | hash
  /-- An array of 20 bytes. -/
  | twenty
  /-- An array of eight bytes. -/
  | eight
  /-- An array of four bytes. -/
  | four
  /-- An array of one byte. -/
  | one
  /-- A signature of OP_CHECKMULTISIG with two bytes for its parse result. -/
  | parsed
  /-- The Taproot data of an engine. -/
  | context

namespace GoType

/-- The linked descriptor. -/
def base : GoType → Word
  | digest => btcdAMD64ShaDigestTypeBase
  | options => btcdAMD64TaprootOptionsTypeBase
  | buffer => btcdAMD64BufferTypeBase
  | annex => btcdAMD64AnnexClosureTypeBase
  | version => btcdAMD64VersionClosureTypeBase
  | verifier => btcdAMD64TaprootVerifierTypeBase
  | hash => btcdAMD64SingleTypeBase
  | twenty => btcdAMD64DigestTypeBase
  | eight => btcdAMD64Bytes8TypeBase
  | four => btcdAMD64Bytes4TypeBase
  | one => btcdAMD64TrueTypeBase
  | parsed => btcdAMD64ParsedSigTypeBase
  | context => btcdAMD64TaprootContextTypeBase

/-- The bytes of the descriptor. -/
def image : GoType → Array (BitVec 8)
  | digest => btcdAMD64ShaDigestType
  | options => btcdAMD64TaprootOptionsType
  | buffer => btcdAMD64BufferType
  | annex => btcdAMD64AnnexClosureType
  | version => btcdAMD64VersionClosureType
  | verifier => btcdAMD64TaprootVerifierType
  | hash => btcdAMD64SingleType
  | twenty => btcdAMD64DigestType
  | eight => btcdAMD64Bytes8Type
  | four => btcdAMD64Bytes4Type
  | one => btcdAMD64TrueType
  | parsed => btcdAMD64ParsedSigType
  | context => btcdAMD64TaprootContextType

/-- The size of an object. -/
def size : GoType → Nat
  | digest => 120
  | options => 64
  | buffer => 40
  | annex => 32
  | version => 40
  | verifier => 160
  | hash => 32
  | twenty => 20
  | eight => 8
  | four => 4
  | one => 1
  | parsed => 32
  | context => 72

/-- The first word of the descriptor is the size of the type. -/
theorem size_eq (k : GoType) :
    readLE (BtcLean.Impl.Btcd.RiscV.Text.text k.base k.image) k.base 8 = word k.size := by
  cases k <;> decide +kernel

/-- The result of one allocation. -/
def Made (p : Permissions) (H : GoHeap) (n : Nat) (s t : State) : Prop :=
  Back s t ∧ (n % 8 = 0 → (t.regs 0).toNat % 8 = 0) ∧ Span p.readable (t.regs 0) n ∧
    Span p.writable (t.regs 0) n ∧ (∀ i, i < n → ¬H.live s.mem (t.regs 0 + word i)) ∧
    (∀ i, i < n → H.live t.mem (t.regs 0 + word i)) ∧
    (∀ i, i < n → t.mem (t.regs 0 + word i) = 0) ∧
    GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] (H.charge n) s.mem t.mem

/-- The library serves every allocation of these types for which there is
room. -/
def Makes (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (k : GoType) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdAMD64NewObjectBase btcdAMD64NewObject I start s →
    s.regs 0 = k.base → Mapped k.base k.image s.mem → Span p.readable k.base k.image.size →
    H.charge k.size ≤ H.room s.mem → Answers lib s (Made p H k.size s)

end GoType

end BtcLean.Impl.ISA.X86
