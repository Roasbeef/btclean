import BtcLean.Impl.ISA.RV64.OpCheckSigShared
import BtcLean.Impl.ISA.RV64.OpCheckSigServed
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBack

/-!
  # The RV64 CHECKSIG opcode leaves its callers alone

  Checked claims:
  * The opcode changes nothing that its callers read, except for the header of
    the main stack.
  * The header has one more item than after both pops.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {c : Call} {live : Word → Prop}
  {old main b : Word} {m : Memory} {d n spent : Nat} {bit : Bool} {t : State}

/-- The memory after the opcode has the depth of the main stack changed twice.
All other changes come from the opcode's steps and from the pushed slot. -/
theorem Pushed.read (pushed : Pushed p H a c main d bit spent
      (storeLE 8 m (c.vm + 296) (word d)) t)
    (span : Span (a.Input p H (storeLE 8 m (c.vm + 296) (word d))) b n)
    (depth : DisjointRead (c.vm + 296) 8 b n)
    (slot : DisjointRead (StackPush.slot main d) 24 b n) : readLE t.mem b n = readLE m b n := by
  obtain ⟨heap, ptr, step, eq, -⟩ := pushed.pushed
  rw [eq, StackPush.read depth slot, step.read span, depth.read_store]

/-- The opcode leaves its callers alone. -/
theorem Pushed.callers (pushed : Pushed p H a c main d bit spent
      (storeLE 8 m (c.vm + 296) (word d)) t)
    (shared : Shared p H a live old (storeLE 8 m (c.vm + 296) (word d)))
    (engine : Span (a.Input p H (storeLE 8 m (c.vm + 296) (word d))) c.vm 440)
    (outer : c.outer = readLE m (dispatchBase old) 8)
    (stack : PushStack p (dispatchBase old) c.vm main d 1003)
    (clear : DisjointRead (dispatchBase old) 472 c.vm 440)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (owned : Allocated p live old c.vm 440)
    (items : ∀ b n, Span live b n → DisjointRead main (24 * 1003) b n) :
    CallersKept live old c.vm m t.mem := by
  have inner {b : Word} {k : Nat} (gap : DisjointRead main (24 * 1003) b k) :
      DisjointRead (StackPush.slot main d) 24 b k :=
    gap.storeField (24 * d) 24 (by have := stack.space; omega)
  refine ⟨?_, fun off k low high => ?_, fun off k fits miss => ?_, fun b k span away => ?_⟩
  · rw [← outer, ← shared.place]
    exact pushed.outer
  · have place : dispatchBase old + word off =
        dispatchBase old + 104 + BitVec.ofNat 64 (off - 104) := by
      rw [BitVec.add_assoc]
      congr 1
      change _ = BitVec.ofNat 64 104 + _
      rw [← BitVec.ofNat_add, word]
      congr 1
      omega
    refine pushed.read ?_ ?_ (inner (array.flip.field off k high))
    · rw [place]
      exact shared.upper.field _ _ (by omega)
    exact (clear.flip.storeField 296 8 (by decide)).field off k high
  · refine pushed.read (engine.field off k fits) ?_ (inner (stack.away.flip.field off k fits))
    refine DisjointRead.atOffsets c.vm fun j => ?_
    have small := j.isLt
    have at_ : (296 : Word).toNat = 296 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact pushed.read (shared.live b k span away)
    ((owned.apart span).storeField 296 8 (by decide)) (inner (items b k span))

end BtcLean.Impl.ISA.RV64.OpCheckSig
