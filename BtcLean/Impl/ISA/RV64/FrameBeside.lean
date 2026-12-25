import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.TaprootReady

/-!
  # Stores to the frame beside a new object on RV64

  The Taproot verifiers of btcd fill a closure on the heap and then store its
  address in a table in their frame. The store to the frame does not change the
  closure.

  Checked claims:
  * A store to the frame keeps the known fields of an object that the routine
    owns.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g o base : Word} {depth cost top : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {area : List (Nat × Nat)}
  {code : Array (BitVec 8)}

/-- A store to the frame that also keeps the fields of an object. -/
theorem putBeside {pc w : Word} {r : Nat → Word} {m heap : Memory} {fs : Fields}
    {n : Nat} {post : State → Prop}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o fs) (within : ∀ f ∈ fs, f.1 + f.2.1 ≤ n)
    (linked : Linked p I start (base, code)) (off : Nat)
    (avoid : Avoid l [(off, 8)] top) (fits : Within [(off, 8)] area)
    (slot : Slot top (word off) 8)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, 8, w) :: l) cost q → H.Grown 0 heap q → Holds q o fs →
      Text.Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + 8 ≤ top := by decide) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have step := h.stored (w := w) off 8 inner
  refine ⟨h.frame.grant slot, run _ next (live.trans step.grown) (fun f mem => ?_)
    (linked.now next.frame)⟩
  exact (step.read (((own.after live).safe).field f.1 f.2.1 (within f mem))
    (((own.after live).parts (rs := [(off, 8)]) h.frame (by simpa using inner)).field f.1 f.2.1
      (within f mem))).trans (fields f mem)

end BtcLean.Impl.ISA.RV64.Taproot
