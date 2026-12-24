import BtcLean.Impl.ISA.Spend.PairAgreement
import BtcLean.Impl.ISA.Spend.PushExample
import BtcLean.Impl.ISA.X86.VerifyWitnessMemory

/-!
  # A concrete x86-64 entry with two pushed bytes

  The five-byte script replaces OP_1 in the caller's inline storage.
  The two pushes fit a one-byte reader. Its allocation contract also
  covers larger requests below 2^31, so the memory model reserves a
  disjoint address interval starting at 0x1000000 for them.

  Checked claims:
  * The script lengths, bytes, canary and caller link share a
    nonoverlapping image with the pinned symbols.
  * The code, caller and stack occupy permitted ranges outside
    the five concrete heap allocations.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)

set_option maxRecDepth 65536

/-- The private reader reservation lies above the linked code. -/
def permissions : Permissions where
  executable x := 0x700000 ≤ x.toNat ∧ x.toNat < 0xc00000
  readable x := x.toNat < 0x81000000
  writable x := (0x4000 ≤ x.toNat ∧ x.toNat < 0x2a000) ∨
    (0x1000000 ≤ x.toNat ∧ x.toNat < 0x81000000)
  protectedCode := by intro x code data; omega

/-- The reader, the first header and payload, then the larger array
and second payload are outside the caller's live memory. -/
def live (x : Word) : Prop :=
  x.toNat < 0x4900 ∨ (0x6000 ≤ x.toNat ∧ x.toNat < 0x29000) ∨
    (0x2a000 ≤ x.toNat ∧ x.toNat < 0x1000000)

variable {a : Word} {n : Nat}

/-- Addresses through the end of the reserved reader pool are readable. -/
theorem readable (fit : a.toNat + n ≤ 0x81000000) :
    UserSpan permissions.readable a n := by
  apply interval (by omega)
  intro x _ bound
  exact ⟨by omega, bound.trans_le fit⟩

/-- The low memory interval covers status, stack and the small allocations. -/
theorem writable (start : 0x4000 ≤ a.toNat) (fit : a.toNat + n ≤ 0x2a000) :
    UserSpan permissions.writable a n := by
  apply interval (by omega)
  intro x lower upper
  exact ⟨by omega, .inl ⟨start.trans lower, upper.trans_le fit⟩⟩

/-- The linked symbols lie in the executable range. -/
theorem executable (start : 0x700000 ≤ a.toNat) (fit : a.toNat + n ≤ 0xc00000) :
    UserSpan permissions.executable a n :=
  VerifyWitness.executable start fit

/-- The caller keeps the input, canary, frames and mapped images live. -/
theorem held (fit : a.toNat + n ≤ 2 ^ 64)
    (away : a.toNat + n ≤ 0x4900 ∨ (0x6000 ≤ a.toNat ∧ a.toNat + n ≤ 0x29000) ∨
      (0x2a000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1000000)) :
    Span live a n := by
  apply interval fit
  intro x lower upper
  unfold live
  omega

/-- Keep the caller and linked images of the number example and replace
only the inline locking bytes and their length. -/
def parts : List Segment :=
  .field 0x201c 0 :: .image 0x3000 (Spend.PushExample.bytes.map UInt8.toBitVec).toArray ::
    .field 0x301c 5 :: VerifyWitness.parts.drop 3

/-- The longer inline script still leaves all image segments disjoint. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- All image reads use this same memory. -/
def memory : Memory := Segment.load parts

/-- The first script has zero bytes and the second has five bytes. -/
theorem lengths :
    readLE memory (regs 7 + 28) 4 = 0 ∧ readLE memory (regs 6 + 28) 4 = 5 := by
  have empty : ∀ i : Nat, i < 8 → memory (regs 7 + 28 + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field (regs 7 + 28) 0) ordered (Segment.listed (i := 0) rfl)
  have five : ∀ i : Nat, i < 8 → memory (regs 6 + 28 + BitVec.ofNat 64 i) =
      ((5 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field (regs 6 + 28) 5) ordered (Segment.listed (i := 2) rfl)
  simp (disch := decide) only [readLE, empty, five]
  exact ⟨rfl, rfl⟩

/-- Each byte of the selected locking script is present inline. -/
theorem script : ∀ i (hi : i < Spend.PushExample.bytes.length),
    memory (regs 6 + Tokenizer.word i) = Spend.PushExample.bytes[i].toBitVec := by
  intro i hi
  have mapped := Segment.mapped (base := regs 6)
    (code := (Spend.PushExample.bytes.map UInt8.toBitVec).toArray) (i := 1) ordered rfl
  have seen := mapped i (by simpa using hi)
  simpa [memory, Tokenizer.word, getElem!_pos, hi] using seen

/-- The thread's canary is the replay value. -/
theorem canary : readLE memory (0x6000 + 40) 8 = 0xc0ffee :=
  Segment.readField (i := 4) ordered rfl

/-- The incoming stack word holds the replay's return address. -/
theorem link : readLE memory (sp + 2632) 8 = 0x5000 :=
  Segment.readField (i := 6) ordered rfl

end BtcLean.Impl.ISA.X86.VerifyPairExample
