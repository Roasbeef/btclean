import BtcLean.Impl.ISA.X86.NumberPop
import BtcLean.Impl.ISA.X86.NumberPush
import BtcLean.Impl.ISA.X86.OpCheckSigImageNow

/-!
  # The code of the number routines in a later memory on x86-64

  PopInt and PushInt need their code, some constants and the write barrier flag
  in the memory. All of this belongs to the inputs, so it stays valid while a
  caller changes other bytes. The caller may also count more bytes as inputs.

  Checked claims:
  * The needs of PopInt and of PushInt hold in every later memory with the same
    inputs, also for a larger set of inputs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {g : Word} {d : Nat}
  {I J : Word → Prop} {start m : Memory}

/-- The flag of the write barrier in the later memory. -/
theorem Quiet.later (h : Quiet p I start) (f : GoFrame p H a g I start m)
    (sub : ∀ x, I x → J x) : Quiet p J m := ⟨h.1.mono fun x one => ⟨one.1, sub x one.2⟩, h.now f⟩

/-- The removal of an item. -/
theorem StackNeeds.later (h : StackNeeds p lib H d I start) (f : GoFrame p H a g I start m)
    (sub : ∀ x, I x → J x) : StackNeeds p lib H d J m where
  nip := h.nip.later f sub
  slices := {
    user := h.slices.user
    code := h.slices.code.later f sub
    move := h.slices.move.later f sub
    copies := h.slices.copies
    type := h.slices.type.later f sub
    quiet := h.slices.quiet.later f sub }
  box := h.box.later f sub
  boxes := h.boxes
  type := h.type.later f sub

/-- The pop of a number. -/
theorem PopCode.later (h : PopCode p lib H d I start) (f : GoFrame p H a g I start m)
    (sub : ∀ x, I x → J x) : PopCode p lib H d J m where
  stack := h.stack.later f sub
  pop := h.pop.later f sub
  number := h.number.later f sub

/-- The push of a number. -/
theorem PushCode.later (h : PushCode p lib H d I start) (f : GoFrame p H a g I start m)
    (sub : ∀ x, I x → J x) : PushCode p lib H d J m where
  user := h.user
  push := h.push.later f sub
  make := h.make.later f sub
  type := h.type.later f sub
  quiet := h.quiet.later f sub
  slices := h.slices

end BtcLean.Impl.ISA.X86
