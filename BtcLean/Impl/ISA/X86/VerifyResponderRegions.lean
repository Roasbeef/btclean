import BtcLean.Impl.ISA.RV64.EngineWitnessSegment
import BtcLean.Impl.ISA.X86.VerifyPositiveSpend

/-!
  # The x86-64 Core OP_1 address space

  The stack, scripts, return PC, canary and heap slots use the
  addresses from CoreSpendCheck. The region containing the two
  allocations lies outside the live set of the caller.

  Checked claims:
  * The writable data range and executable text range are disjoint.
  * Neither operator new scratch region overlaps that call's live bytes.
  * The two aligned allocations are readable, writable and fresh.
    The second also avoids the byte allocated by the first.
-/

namespace BtcLean.Impl.ISA.X86.VerifyWitness

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (interval)
open Eval.Numeric (serializerLive owned)

/-- The interpreter frame begins 2632 bytes below the incoming link. -/
def sp : Word := 0x275c0

/-- The number serializer reserves another 136 bytes. -/
def low : Word := 0x27538

/-- Code, runtime data and stack all lie in canonical user space.
The writable region ends below the linked text. -/
def permissions : Permissions where
  executable x := 0x700000 ≤ x.toNat ∧ x.toNat < 0xc00000
  readable x := x.toNat < 0x1000000
  writable x := 0x4000 ≤ x.toNat ∧ x.toNat < 0x29000
  protectedCode := by intro x code data; omega

/-- The base live set excludes the heap and the scratch range from
the first allocator's frame to the start of StackMove. The serializer
adds its own lower 32 bytes to this set for the first call only. -/
def live (x : Word) : Prop :=
  x.toNat < 0x5500 ∨ (0x6000 ≤ x.toNat ∧ x.toNat < 0x27528) ∨ 0x27558 ≤ x.toNat

variable {a : Word} {n : Nat}

/-- Every range below the end of the image is readable. -/
theorem readable (fit : a.toNat + n ≤ 0x1000000) :
    UserSpan permissions.readable a n := by
  apply interval (by omega)
  intro x _ bound
  exact ⟨by omega, bound.trans_le fit⟩

/-- The writable interval covers the error slot, heap and stack. -/
theorem writable (start : 0x4000 ≤ a.toNat) (fit : a.toNat + n ≤ 0x29000) :
    UserSpan permissions.writable a n := by
  apply interval (by omega)
  intro x lower upper
  exact ⟨by omega, start.trans lower, upper.trans_le fit⟩

/-- A symbol in the linked text range can execute. -/
theorem executable (start : 0x700000 ≤ a.toNat) (fit : a.toNat + n ≤ 0xc00000) :
    UserSpan permissions.executable a n := by
  apply interval (by omega)
  intro x lower upper
  exact ⟨by omega, start.trans lower, upper.trans_le fit⟩

/-- Ranges outside the heap area and allocator scratch belong to the live set. -/
theorem held (fit : a.toNat + n ≤ 2 ^ 64)
    (away : a.toNat + n ≤ 0x5500 ∨ (0x6000 ≤ a.toNat ∧ a.toNat + n ≤ 0x27528) ∨
      0x27558 ≤ a.toNat) :
    Span live a n := by
  apply interval fit
  intro x lower upper
  unfold live
  omega

/-- The 16 bytes below each allocation link are available for the
linked operator new to save RBX and push its own link to malloc. -/
theorem scratch :
    Span (fun x => ¬serializerLive live low x) (low - 16) 16 ∧
    Span (fun x => ¬owned live 0x5500 x) (low + 32 - 16) 16 := by
  constructor
  · apply interval (by decide)
    intro x lower upper
    change 0x27528 ≤ x.toNat at lower
    change x.toNat < 0x27528 + 16 at upper
    rintro (caller | extra)
    · unfold live at caller
      omega
    · rw [BitVec.toNat_sub] at extra
      have bottom : low.toNat = 0x27538 := rfl
      omega
  · apply interval (by decide)
    intro x lower upper
    change 0x27548 ≤ x.toNat at lower
    change x.toNat < 0x27548 + 16 at upper
    rintro (caller | rfl)
    · unfold live at caller
      omega
    · exact (by decide : ¬0x27548 ≤ (0x5500 : Word).toNat) lower

/-- The first response provides a one-byte allocation outside all
live memory, including the serializer's extra stack slots. -/
theorem buffer : Number.Allocation (serializerLive live low) permissions 0x5500 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lower upper
  have eq : x = 0x5500 := by
    apply BitVec.eq_of_toNat_eq
    omega
  subst x
  unfold serializerLive live low
  decide

/-- The array of one vector header occupies 24 bytes at the second
aligned address, disjoint from the first allocation. -/
theorem header : StackMove.Allocation (owned live 0x5500) permissions 0x5600 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lower upper
  change 0x5600 ≤ x.toNat at lower
  change x.toNat < 0x5600 + 24 at upper
  rintro (outside | rfl)
  · unfold live at outside
    omega
  · exact (by decide : ¬0x5600 ≤ (0x5500 : Word).toNat) lower

end BtcLean.Impl.ISA.X86.VerifyWitness
