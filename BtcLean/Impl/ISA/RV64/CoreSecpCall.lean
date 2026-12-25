import BtcLean.Impl.ISA.RV64.CoreHeapCall
import BtcLean.Impl.ISA.RV64.CoreSecpLibrary

/-!
  # A secp256k1 call from RV64 code

  The caller shows what the function needs and continues from any admitted
  result.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
  * The function's stack lies below the caller's stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {lib : Library} {sp back a : Word} {g : Nat → Word} {m : Memory}
  {u : State} {post : State → Prop} {depth size above n : Nat} {k : SecpService} {pc : Word}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

private theorem secpStack_eq (sp : Word) :
    sp - BitVec.ofNat 64 secpStack = sp + 18446744073709502464#64 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- The caller continues from every result. -/
theorem Calling.secp (call : Calling sp g m k.base back u)
    (cover : lib.Covers (secpLibrary p encode sig)) (mapped : SecpMapped p u.mem)
    (room : Room p depth size above sp)
    (fit : (18446744073709502464#64 + BitVec.ofNat 64 depth).toNat + 49152 ≤ depth + size)
    (even : back.toNat % 2 = 0)
    (context : u.regs 10 = coreRV64SecpContextBase) (needs : k.needs p encode sig u)
    (next : ∀ v, CallSite sp g back v → k.effect encode sig u v → Served p lib post v) :
    Served p lib post u := by
  have entry : AbiEntry p secpStack u := by
    refine call.entry room.aligned even ?_ ?_
    · rw [secpStack_eq]
      exact room.span _ _ (by unfold secpStack; omega)
    · rw [secpStack_eq]
      exact room.own _ _ (by unfold secpStack; omega)
  exact .cover cover ⟨k, call.pc, mapped, entry, context, needs⟩ fun v reply =>
    next v (call.returned reply.1) (reply.2 k call.pc)

/-- The stack of the function, as an offset from the caller's stack
pointer. -/
theorem Calling.secpScratch (call : Calling sp g m pc back u) :
    secpScratch u = (sp + 18446744073709502464#64, 49152) := by
  rw [CoreSpend.secpScratch, call.top, secpStack_eq]
  rfl

/-- A range outside the function's stack. -/
theorem Calling.clearOfCall (call : Calling sp g m pc back u)
    (away : Apart (sp + 18446744073709502464#64, 49152) (a, n)) : ClearOfCall u a n := by
  rw [ClearOfCall, call.top, secpStack_eq]
  exact away.reads

end BtcLean.Impl.ISA.RV64.CoreSpend
