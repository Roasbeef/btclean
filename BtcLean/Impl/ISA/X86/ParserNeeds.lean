import BtcLean.Impl.ISA.RV64.EcdsaSlice
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.X86.EncodingNeeds

/-!
  # What the btcd signature parser needs on x86-64

  btcd asks its secp256k1 package whether a public key and a signature parse.
  The instructions of that package stay outside the proof. This module states
  the contract of these two calls and collects the linked code of the parser.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function at `base` returns `answer` for every slice that a script can
hold. The call has `depth` bytes of stack below its return address and takes at
most `fee` from the heap. -/
def Parses (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (base : Word) (code : Array (BitVec 8)) (answer : List UInt8 → Bool) :
    Prop :=
  ∀ (bytes : List UInt8) (s : State), GoEnter p H depth 32 base code I start s →
    Slice (Reads p H ⟨s.regs 4, depth, 32⟩ s.mem) s.mem (s.regs 0) (s.regs 3) (s.regs 1) bytes →
    bytes.length ≤ 520 → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧
      (t.regs 0).truncate 8 = (if answer bytes then 1 else 0 : BitVec 8) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem) s

/-- The code and the calls of the parser with `depth` bytes of stack below its
frame. One parse call takes at most `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The code of ParseBaseSigAndPubkey. -/
  code : Linked p I start (btcdAMD64ParseBaseSigAndPubkeyBase, btcdAMD64ParseBaseSigAndPubkey)
  /-- The encoding checks. -/
  checks : ∃ d, 8 + (56 + d) ≤ depth ∧ Checks p lib H d I start
  /-- The code of the key parser. -/
  keyCode : Linked p I start (btcdAMD64ECDSAPubKeyParsesBase, btcdAMD64ECDSAPubKeyParses)
  /-- The code of the signature parser. -/
  sigCode : Linked p I start (btcdAMD64ECDSASignatureParsesBase, btcdAMD64ECDSASignatureParses)
  /-- The two words of the error that reports a failed parse. -/
  error : Constant p I start (btcdAMD64ErrECDSAParseBase, btcdAMD64ErrECDSAParse)
  /-- The key parser accepts the SEC1 encodings. -/
  keys : ∃ d, 8 + d ≤ depth ∧ Parses p lib H d fee I start btcdAMD64ECDSAPubKeyParsesBase
    btcdAMD64ECDSAPubKeyParses keyParses
  /-- The signature parser accepts what the lax DER parser reads as two scalars
  in range. -/
  signatures : ∃ d, 8 + d ≤ depth ∧ Parses p lib H d fee I start
    btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses signatureParses

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee : Nat} {I : Word → Prop}
  {start : Memory}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth fee I start) : Canonical p :=
  let ⟨_, _, checks⟩ := h.checks
  checks.user

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee I start) : 8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.checks
  omega

end BtcLean.Impl.ISA.X86.SigParse
