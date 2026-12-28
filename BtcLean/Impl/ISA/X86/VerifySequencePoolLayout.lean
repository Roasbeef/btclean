import BtcLean.Impl.ISA.Core.SequencePoolSpace
import BtcLean.Impl.ISA.X86.VerifyPairExampleReply
import BtcLean.Impl.ISA.X86.VerifySequenceRuntime

/-!
  # Heap and caller permissions for x86-64 push sequences

  The linked client can read the original caller, code and a virtual
  heap. Writes are confined to low caller storage and the heap. The
  allocator tracks its next payload using a private word above both.

  Checked claims:
  * Every heap address meets the canonical read and write requirements.
  * The counter, stub and resolved library slot are outside client writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

/-- The first address of the large storage arena, above everything else. -/
def arenaStart : Nat := 0x20000000000

/-- The size of the large storage arena in bytes. -/
def arenaSize : Nat := 0x6E0000000000

/-- The address lies in the large storage arena. -/
def InArena (x : Word) : Prop := arenaStart ≤ x.toNat ∧ x.toNat < arenaStart + arenaSize

/-- Permit the original caller and heap with read-only loader data. The large
arena can be read and written too. -/
def permissions : Permissions where
  executable x := (0x50000 ≤ x.toNat ∧ x.toNat < 0xc00000)
  readable x := x.toNat < 0x90000000 ∨ InArena x
  writable x := (0x4000 ≤ x.toNat ∧ x.toNat < 0x2a000 ∧
      (x.toNat < 0x6028 ∨ 0x6030 ≤ x.toNat)) ∨
    (0x4000000 ≤ x.toNat ∧ x.toNat < 0x90000000) ∨ InArena x
  protectedCode := by
    intro x text write
    simp only [InArena, arenaStart, arenaSize] at write
    omega

/-- Runtime calls keep the caller, the script and every linked image. -/
def live (x : Word) : Prop := x.toNat < 0x4000000

/-- The private word counts completed payload allocations. -/
def tag : Word := 0x90000000

/-- The loader resolves memmove to this external entry. -/
def move : Word := 0x5300

/-- Every address below the heap is protected. -/
theorem lower : Low live := fun _ h => h

/-- The common heap fits the allowed x86-64 user range. -/
theorem access : Access (UserPermit permissions.readable) (UserPermit permissions.writable) := by
  intro a lo hi
  exact ⟨⟨by omega, .inl hi⟩, by omega, .inr (.inl ⟨lo, hi⟩)⟩

variable {a : Word} {n : Nat}

/-- The caller, loader and virtual heap are readable. -/
theorem readable (fit : a.toNat + n ≤ 0x90000000) :
    UserSpan permissions.readable a n := by
  apply interval (by omega)
  intro x _ upper
  exact ⟨by omega, .inl (upper.trans_le fit)⟩

/-- The low caller region covers the stack and the status word. The stack guard
at 0x6028 is not writable. -/
theorem writable (start : 0x4000 ≤ a.toNat) (fit : a.toNat + n ≤ 0x2a000)
    (clear : a.toNat + n ≤ 0x6028 ∨ 0x6030 ≤ a.toNat := by first | decide | omega) :
    UserSpan permissions.writable a n := by
  apply interval (by omega)
  intro x lower upper
  exact ⟨by omega, .inl ⟨start.trans lower, upper.trans_le fit, by omega⟩⟩

/-- The executable region includes the linked library stub. -/
theorem executable (start : 0x50000 ≤ a.toNat) (fit : a.toNat + n ≤ 0xc00000) :
    UserSpan permissions.executable a n := by
  apply interval (by omega)
  intro x lower upper
  exact ⟨by omega, start.trans lower, upper.trans_le fit⟩

/-- Low caller memory remains live. -/
theorem held (fit : a.toNat + n ≤ 0x4000000) : Span live a n :=
  interval (by omega) (fun _ _ upper => upper.trans_le fit)

/-- The allocator's counter lies outside client write permissions. -/
theorem privateTag : Span (fun x => ¬permissions.writable x) tag 8 := by
  apply interval (by decide)
  intro x lower upper write
  change 0x90000000 ≤ x.toNat at lower
  change x.toNat < 0x90000000 + 8 at upper
  simp only [permissions, InArena, arenaStart, arenaSize] at write
  omega

/-- The client cannot change the loader's slot or its linked stub. -/
theorem fixed :
    Span (fun x => ¬permissions.writable x) (0 + coreAMD64MemmoveSlot) 8 ∧
    Span (fun x => ¬permissions.writable x) (0 + coreAMD64MemmovePLTBase)
      coreAMD64MemmovePLT.size := by
  constructor
  all_goals
    apply interval (by decide +kernel)
    intro x lower upper write
    simp only [permissions, InArena, arenaStart, arenaSize] at write
    norm_num [coreAMD64MemmoveSlot, coreAMD64MemmovePLTBase, coreAMD64MemmovePLT] at lower upper
    omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool
