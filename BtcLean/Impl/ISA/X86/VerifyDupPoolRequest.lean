import BtcLean.Impl.ISA.X86.VerifyDupSpend
import BtcLean.Impl.ISA.X86.VerifySplitPool

/-!
  # Allocating the x86-64 OP_DUP temporary

  The unlocking interpreter already released its reader. The
  duplicate handler has no live reader, so operator new can
  return the same size class for its temporary.

  Checked claims:
  * The new temporary misses all prior slots and payloads, the caller and
    both spill words.
  * Its allocation and first transfer preserve the payload counter
    and resolved import.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (reader headers payload Earlier reader_fresh)
open Core.StackItems (withItems withRegion)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)

set_option maxRecDepth 32768

variable {s t u : State} {m : Memory} {buf old ptr : Word} {n : Nat}
  {keep : Word → Prop} {sig bytes : List UInt8}

private theorem allocated {d count : Nat} (ready : Supply s.mem d) (bound : n ≤ 520)
    (via : Eval.Dup.Allocated permissions keep respond 0 sp old ptr n s t count) :
    ptr = reader n ∧ Supply t.mem d := by
  obtain ⟨call, back, trace, pc, _, _, top, ret, arg, reply, _, value, path⟩ := via
  rw [duplicateAt pc top ret arg bound, Option.some.injEq] at reply
  subst back
  have next := ready.path trace
  exact ⟨value.symm, Supply.path (s := resume call _) next path⟩

/-- A full stack in the pool can allocate the temporary from a
reader slot with no overlap with the occupied stack or caller. -/
theorem allocatorAt {items : Core.StackItems.Items}
    (ready : Supply s.mem items.length) (prior : Earlier live items)
    (depth : items.length ≤ 1000) (pos : 0 < n) (bound : n ≤ 520) :
    Eval.Dup.Allocator permissions (withItems live items) respond 0 sp
      (headers items.length) n s items.length := by
  have fresh := reader_fresh (cap := 0) access
    (prior.belowReader depth (show items.length ≤ 2000 by omega)) (by decide) pos (by omega)
  constructor
  · intro call _ pc _ _ top _ ret arg
    refine ⟨_, duplicateAt pc top ret arg bound, resumed _ _ _, ?_⟩
    apply Core.StackItems.restrictFresh fresh
    rintro _ (h | old)
    · exact .inl h.1
    exact .inr old
  intro ptr t via
  obtain ⟨rfl, _⟩ := allocated ready bound via
  have addr := Core.SequencePool.reader_nat pos bound
  exact separate (by decide) (by omega)
    (.inl (le_trans (by decide : (sp - 24).toNat + 16 ≤ 0x4400000) (by omega)))

/-- The allocation link selects a released reader slot, disjoint
from both operator new spills and from the inherited stack. -/
theorem allocator (ready : Supply s.mem 1)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520) :
    Eval.Dup.Allocator permissions (withItems live [(payload 0, bytes)]) respond 0 sp
      (headers 1) bytes.length s := by
  have prior : Earlier live [(payload 0, bytes)] := lower.empty.append (by decide) bound
  exact allocatorAt ready prior (by simp) pos bound

/-- The one-byte store and the resolved transfer both keep the
same temporary allocation, payload count and import. -/
theorem prepared {d count : Nat} (ready : Supply s.mem d) (bound : n ≤ 520)
    (path : Eval.Dup.ViaTemporary permissions keep respond 0 move sp old buf ptr n s t count) :
    ptr = reader n ∧ Supply t.mem d := by
  obtain ⟨mid, back, alloc, copy, tail⟩ := path
  obtain ⟨eq, supplied⟩ := allocated ready bound alloc
  refine ⟨eq, Supply.path (s := back) ?_ tail⟩
  unfold Eval.Dup.ViaCopy at copy
  split at copy
  · exact supplied.path copy
  obtain ⟨_, moved, trace⟩ := copy
  exact (supplied.moved moved).path trace

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup
