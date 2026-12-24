import BtcLean.Impl.ISA.X86.VerifyPairExampleMemory

/-!
  # Allocation ranges in the two-push x86-64 example

  The one-byte reader, both header allocations and both payloads
  occupy the replay addresses. Each new range is checked against
  all earlier live ranges.

  Checked claims:
  * The reader can provide any positive request below 2^31.
  * The five reached allocations are separate and accessible.
  * Neither client permissions nor the live set include the
    allocator's private byte.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)
open Eval.Payload (withBuffer withStack appending)
open StackCopy (withHeader DataAllocation)
open Tokenizer (word)

set_option maxRecDepth 65536

/-- The allocator alone records the width of the last header request. -/
def tag : Word := 0x90000000

/-- The linked client cannot read or overwrite the private byte. -/
theorem privateTag : ¬permissions.readable tag ∧ ¬permissions.writable tag := by
  unfold permissions tag
  dsimp
  decide

/-- The reader reserves the small address only for the actual request. -/
def readerPtr (size : Word) : Word := if size = 1 then 0x4900 else 0x1000000

/-- Larger reader requests fit the separate virtual address range. -/
theorem reader (n : Nat) (bound : n < 2 ^ 31) :
    DataAllocation live permissions (readerPtr (word n)) n := by
  unfold readerPtr
  split
  · rename_i eq
    have one := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at one
    change n = 1 at one
    subst n
    refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
      by decide, by decide, fun _ h => by omega⟩
    apply interval (by decide)
    intro x lo hi
    change 0x4900 ≤ x.toNat at lo
    change x.toNat < 0x4900 + 1 at hi
    unfold live
    omega
  · have fixed : (0x1000000 : Word).toNat = 0x1000000 := rfl
    refine ⟨⟨by decide, readable (by omega), ?_⟩, ?_, by decide, by omega,
      fun _ h => by omega⟩
    · apply interval (by omega)
      intro x lo hi
      unfold live
      omega
    · apply interval (by omega)
      intro x lo hi
      exact ⟨by omega, .inr ⟨lo, by omega⟩⟩

/-- The second insertion protects the reader and the first stack item. -/
abbrev prior := appending live 0x5600 0x5800 0x4900 1 1

/-- Neither header call must preserve the allocator's own byte. -/
theorem tagOutside : ¬withBuffer live 0x4900 1 tag ∧ ¬prior tag := by
  unfold prior appending withStack withBuffer withHeader live tag
  decide

/-- The first 24-byte header avoids the reader. -/
theorem header :
    StackMove.Allocation (withBuffer live 0x4900 1) permissions 0x5600 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lo hi
  simp [withBuffer, live, BitVec.toNat_sub] at lo hi ⊢
  omega

/-- The first payload is separate from the header and reader. -/
theorem payload :
    DataAllocation (withHeader (withBuffer live 0x4900 1) 0x5600) permissions 0x5800 1 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lo hi
  simp [withBuffer, withHeader, live, BitVec.toNat_sub] at lo hi ⊢
  omega

/-- The 48-byte array leaves both old allocations and the reader intact. -/
theorem array :
    DataAllocation prior permissions 0x29400 48 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lo hi
  simp [prior, appending, withStack, withBuffer, withHeader, live, BitVec.toNat_sub] at lo hi ⊢
  omega

/-- The last payload is fresh even while both header allocations are live. -/
theorem top :
    DataAllocation (withBuffer prior 0x29400 48) permissions 0x29600 1 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lo hi
  simp [prior, appending, withStack, withBuffer, withHeader, live, BitVec.toNat_sub] at lo hi ⊢
  omega

end BtcLean.Impl.ISA.X86.VerifyPairExample
