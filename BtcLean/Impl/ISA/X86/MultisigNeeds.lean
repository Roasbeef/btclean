import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.X86.EcdsaNeeds
import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.LegacyNeeds
import BtcLean.Impl.ISA.X86.ParserNeeds
import BtcLean.Impl.ISA.X86.RemovalNeeds
import BtcLean.Impl.ISA.X86.SigCacheChecks

/-!
  # What btcd's opcodeCheckMultiSig needs on x86-64

  This record collects the linked code of the opcode, what its callees need,
  and the runtime calls that allocate its tables, its signature records and its
  answer.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code and the callees with `depth` bytes of stack below the frame of the
opcode. One parse call takes at most `fee` from the heap, the double hash at
most `hashFee` and the ECDSA call at most `checkFee`. CheckSignature meets its
contract for the signature caches that `C` allows. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee hashFee checkFee : Nat)
    (I : Word → Prop) (start : Memory) (C : Word → Prop := (· = 0)) : Prop where
  /-- The opcode itself. -/
  code : Linked p I start (btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig)
  /-- The code that removes a number from the stack. -/
  pop : Linked p I start (btcdAMD64StackPopIntBase, btcdAMD64StackPopInt)
  /-- The code that removes an item from the stack. -/
  nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)
  /-- The code that decodes a number. -/
  number : Linked p I start (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)
  /-- The two pops have enough stack. -/
  room : 200 ≤ depth
  /-- The allocation of a slice. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The runtime allocates slices. -/
  slices : ∃ d, 8 + d ≤ depth ∧ Slices p lib H d
  /-- The descriptors of the elements of the two tables. -/
  rows : ∀ k ∈ [GoElement.slice, GoElement.parsedPointer], Constant p I start (k.base, k.image)
  /-- The allocation of an object. -/
  create : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The runtime allocates objects. -/
  makes : ∃ d, 8 + d ≤ depth ∧ GoType.Makes p lib H d
  /-- The descriptors of a signature record and of the byte of a true answer. -/
  types : ∀ k ∈ [GoType.parsed, GoType.one], Constant p I start (k.base, k.image)
  /-- The encoding checks. -/
  checks : ∃ d, 8 + (56 + d) ≤ depth ∧ SigParse.Checks p lib H d I start
  /-- The code of the key parser. -/
  keyCode : Linked p I start (btcdAMD64ECDSAPubKeyParsesBase, btcdAMD64ECDSAPubKeyParses)
  /-- The code of the signature parser. -/
  sigCode : Linked p I start (btcdAMD64ECDSASignatureParsesBase, btcdAMD64ECDSASignatureParses)
  /-- The key parser accepts the SEC1 encodings. -/
  keys : ∃ d, 8 + d ≤ depth ∧ SigParse.Parses p lib H d fee I start
    btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses keyParses
  /-- The signature parser accepts what the lax DER parser reads as two scalars
  in range. -/
  signatures : ∃ d, 8 + d ≤ depth ∧ SigParse.Parses p lib H d fee I start
    btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses signatureParses
  /-- The removal of a signature has enough stack. -/
  remove : ∃ d, 8 + (184 + d) ≤ depth ∧ Removal.Needs p lib H d I start
  /-- The signature hash has enough stack. -/
  digest : ∃ d, 8 + (240 + d) ≤ depth ∧ Legacy.Needs p lib H d hashFee I start
  /-- The signature check has enough stack. -/
  check : ∃ d, 8 + (120 + d) ≤ depth ∧ Ecdsa.Needs p lib H d checkFee I start
  /-- CheckSignature meets its contract for the caches that `C` allows, with
  enough stack. -/
  cacheCheck : ∃ d, 8 + d ≤ depth ∧ SigCache.Checks p lib H d checkFee I start C

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee hashFee checkFee : Nat}
  {I : Word → Prop} {C : Word → Prop} {start : Memory}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth fee hashFee checkFee I start C) : Canonical p :=
  let ⟨_, _, needs⟩ := h.check
  needs.user

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee hashFee checkFee I start C) : 8 ≤ depth :=
  le_trans (by decide) h.room

/-- The tables of the opcodes and the flag of the write barrier. -/
theorem Needs.flag (h : Needs p lib H depth fee hashFee checkFee I start C) : Opcodes p I start :=
  let ⟨_, _, needs⟩ := h.digest
  needs.flag

end BtcLean.Impl.ISA.X86.Multisig
