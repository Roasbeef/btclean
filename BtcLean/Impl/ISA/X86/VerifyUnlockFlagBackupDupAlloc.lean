import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupReserve
import BtcLean.Impl.ISA.X86.VerifyDupPoolRuntime

/-!
  # OP_DUP allocation with a protected P2SH backup

  The reader pool, array pool and active payloads end below
  the saved copy. The private allocator counter lies above it.
  The same deterministic service can retain that extra region.

  Checked claims:
  * Allocations below the saved vector remain disjoint.
  * Updating the private counter preserves the entire saved region.
  * The temporary is available outside both inherited stacks.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (Items withItems withRegion)
open Core.SequencePool (Earlier Reserved reader reader_nat reader_fresh)
open StackCopy (DataAllocation)
open VerifyPairExample (resumed)

variable {keep more : Word → Prop} {items : Items} {a : Word}

/-- The additional protected bytes all lie in the backup interval. -/
def Extended (keep more : Word → Prop) : Prop :=
  ∀ x, more x → withRegion keep vector 4096 x

/-- Adding the same new allocation preserves the relation between
the two live sets, before and after stack growth. -/
theorem Extended.region (h : Extended keep more) (a : Word) (k : Nat) :
    Extended (withRegion keep a k) (withRegion more a k) := by
  rintro x (old | new)
  · exact (h x old).imp_left Or.inl
  exact .inl (.inr new)

/-- A fresh allocation below the saved region is still available
when the interpreter protects the backup as well. -/
theorem Extended.alloc (h : Extended keep more)
    (alloc : DataAllocation keep permissions a n) (hi : a.toNat + n ≤ vector.toNat) :
    DataAllocation more permissions a n :=
  StackItems.restrictFresh (StackItems.extendFresh alloc
    (separate (by decide) alloc.2.1.1 (.inr hi))) h

/-- The third payload advances the counter without writing any
byte of the old data, either array, or the saved P2SH region. -/
theorem Extended.counter (h : Extended keep more) (space : Reserved 2 keep) (s : State) :
    GetOp.Resumes more s (give s 2) := by
  refine ⟨rfl, rfl, rfl, (resumed more s _).2.2.2.1, ?_⟩
  intro x hx
  rcases h x hx with old | saved
  · exact (give_keeps space (by decide) s).2.2.2.2 x old
  apply ite_eq_right
  intro write
  have upper := (Core.SequencePool.region (pointer := vector) (n := 4096)
    (by decide) saved).2
  have lower := (Core.SequencePool.region (pointer := tag) (n := 8) (by decide) write).1
  exact (not_le_of_gt (lt_of_lt_of_le upper (by decide))) lower

/-- Lifting the caller's protection leaves the earlier payloads in place. -/
theorem extendedItems (items : Items) :
    Extended (withItems live items) (withItems reserved items) :=
  fun _ h => StackItems.withItems_region (live := live) (items := items)
    (addr := vector) (n := 4096) ▸ h

/-- The checked handler's first call can reuse a reader buffer.
It is below the saved stack and clear of both allocator spills. -/
theorem temporary (prior : Earlier live items) (depth : items.length = 2)
    (pos : 0 < n) (bound : n ≤ 520) :
    Eval.Dup.Allocator permissions (withItems reserved items) respond 0 sp
      (Core.SequencePool.headers 2) n s 2 := by
  have addr := reader_nat pos bound
  have fresh := reader_fresh (cap := 0) access
    (prior.belowReader (by omega) (count := 2) (by decide)) (by decide) pos (by omega)
  constructor
  · intro call _ pc _ _ top _ ret arg
    refine ⟨_, duplicateAt pc top ret arg bound, resumed _ _ _, ?_⟩
    have alloc := ((extendedItems items).region (Core.SequencePool.headers 2) 48).alloc fresh
      (by
        change (reader n).toNat + n ≤ 0x4580000
        omega)
    apply StackItems.restrictFresh alloc
    rintro _ (h | old)
    · exact .inl h.1
    exact .inr old
  intro ptr t via
  obtain ⟨call, back, _, pc, _, _, top, ret, arg, reply, _, value, _⟩ := via
  rw [duplicateAt pc top ret arg bound, Option.some.injEq] at reply
  subst back
  rw [← value]
  change DisjointRead (sp - 24) 16 (reader n) n
  exact separate (by decide) (by omega)
    (.inl (le_trans (by decide : (sp - 24).toNat + 16 ≤ 0x4400000) (by omega)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
