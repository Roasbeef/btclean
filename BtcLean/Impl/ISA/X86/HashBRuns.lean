import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # What btcd's callers need to know about HashB on x86-64

  The option of the annex serializes the annex to a buffer with WriteVarBytes
  and hashes the bytes with chainhash.HashB. This module states what a caller
  provides and what every run does.

  Checked claims:
  * The facts stay valid for a caller with more inputs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Every run of HashB returns the SHA-256 digest of its argument in a new slice.
A run may use `depth` bytes of stack and takes at most `fee` from the heap. The
inputs of the caller contain `K` with the values of `code`. -/
def HashBRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 32 btcdAMD64HashBBase btcdAMD64HashB I start s → input.length ≤ most →
    s.regs 3 = word input.length →
    input.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) input.length →
    ShaReply.argument s.mem (s.regs 0) (s.regs 3) = input → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ New p H (t.regs 0) 32 s.mem t.mem ∧ t.regs 3 = 32 ∧
      t.regs 1 = 32 ∧ ShaReply.argument t.mem (t.regs 0) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem) s

/-- The facts for a caller with more inputs. -/
theorem HashBRuns.widen {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I K : Word → Prop} {code m : Memory} (h : HashBRuns p lib H depth most fee K code)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = code x) :
    HashBRuns p lib H depth most fee I m :=
  fun J start input s sub' same' => h J start input s (fun x mem => sub' x (sub x mem))
    fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.X86
