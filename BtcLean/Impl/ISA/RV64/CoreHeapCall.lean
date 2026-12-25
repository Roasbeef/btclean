import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.CoreRoom

/-!
  # A storage call from RV64 code

  Every call to a storage function has the same shape. The caller shows
  what the function needs and continues from any admitted result.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
  * The caller resumes at its return address with the same live
    registers and the effect of the function.
  * The function's stack lies in the caller's stack range.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {sp back : Word}
  {g : Nat → Word} {m : Memory} {u : State} {post : State → Prop} {depth size above : Nat}
  {k : HeapService}

/-- 4096 bytes below the stack pointer hold the stack of a storage function. -/
theorem callStack_eq (sp : Word) :
    sp - BitVec.ofNat 64 4096 = sp + 18446744073709547520#64 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- The caller continues from every result of a storage function. -/
theorem Calling.storage (call : Calling sp g m k.base back u)
    (cover : lib.Covers (heapLibrary H)) (room : Room p depth size above sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (even : back.toNat % 2 = 0) (needs : k.needs H u)
    (next : ∀ v, CallSite sp g back v → k.effect H u v → Served p lib post v) :
    Served p lib post u := by
  have entry : AbiEntry p 4096 u := by
    refine call.entry room.aligned even ?_ ?_
    · rw [callStack_eq]
      exact room.span _ _ (by omega)
    · rw [callStack_eq]
      exact room.own _ _ fit
  exact .cover cover ⟨k, call.pc, entry, needs⟩ fun v reply =>
    next v (call.returned reply.1) (reply.2 k call.pc)

/-- The stack of a storage function, as an offset from the caller's
stack pointer. -/
theorem Calling.scratch (call : Calling sp g m k.base back u) :
    heapScratch u = [(sp + 18446744073709547520#64, 4096)] := by
  rw [heapScratch, call.top, ← callStack_eq]
  rfl

end BtcLean.Impl.ISA.RV64.CoreSpend
