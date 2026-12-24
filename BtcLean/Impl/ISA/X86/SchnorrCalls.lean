import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.SliceArg
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The BIP340 calls of btcd on x86-64

  The verifier of a Taproot signature calls the btcec package three times. It
  parses the public key, it parses the signature, and it verifies the signature
  over the signature hash. The code of that package stays outside the proof.
  This module states what each call needs and what it returns.

  ParsePubKey refuses a null pointer before it looks at the length. A key of 32
  bytes therefore needs a pointer that is not null.

  Checked claims:
  * The contract names the exact registers, ranges and results of each call.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the three calls. Each call may use `depth` bytes of
stack and takes at most `fee` from the heap. No slice has more than `most`
bytes. -/
structure SchnorrCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- ParsePubKey returns an error, whose type word is not zero, exactly if the
  key does not parse. -/
  key : ∀ (I : Word → Prop) (start : Memory) (key : List UInt8) (s : State),
    GoEnter p H depth 32 btcdAMD64SchnorrParsePubKeyBase btcdAMD64SchnorrParsePubKey I start s →
    SliceArg p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) key →
    key.length ≤ most → (key.length = 32 → s.regs 0 ≠ 0) → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ (t.regs 3 = 0 ↔ Schnorr.keyParses key = true) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem
  /-- SchnorrSignatureParse returns an error, whose type word is not zero,
  exactly if the signature does not parse. -/
  sig : ∀ (I : Word → Prop) (start : Memory) (sig : List UInt8) (s : State),
    GoEnter p H depth 32 btcdAMD64SchnorrSignatureParseBase btcdAMD64SchnorrSignatureParse I
      start s →
    SliceArg p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) sig →
    sig.length ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ (t.regs 0 = 0 ↔ Schnorr.sigParses sig = true) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem
  /-- SchnorrVerify returns the BIP340 verdict in the low byte. -/
  verify : ∀ (I : Word → Prop) (start : Memory) (key sig hash : List UInt8) (s : State),
    GoEnter p H depth 80 btcdAMD64SchnorrVerifyBase btcdAMD64SchnorrVerify I start s →
    SliceArg p H ⟨s.regs 4, depth, 80⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) key →
    SliceArg p H ⟨s.regs 4, depth, 80⟩ s.mem (s.regs 7) (s.regs 6) (s.regs 8) sig →
    SliceArg p H ⟨s.regs 4, depth, 80⟩ s.mem (s.regs 9) (s.regs 10) (s.regs 11) hash →
    key.length ≤ most → sig.length ≤ most → hash.length = 32 →
    (key.length = 32 → s.regs 0 ≠ 0) → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      t.regs 0 &&& 0xff = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 72)] fee s.mem t.mem

end BtcLean.Impl.ISA.X86
