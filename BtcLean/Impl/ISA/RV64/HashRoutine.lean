import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.RV64.HashEnter
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SpendImages

/-!
  # The routines that a hash opcode calls on RV64

  A hash opcode of btcd calls the allocator for an array and a hash function
  that returns its digest on the stack. This module says what each call does.
  The statement covers library contracts and proved routines alike.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine at `entry` returns the digest of its argument, `wide` bytes, in
the first argument slots of the caller. It uses `depth` bytes of stack and takes
at most `fee` from the heap. -/
def HashRoutine (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (entry : Word) (wide depth fee : Nat) (hash : List UInt8 → List UInt8) : Prop :=
  ∀ (s : State) (bytes : List UInt8) (out : State → Prop),
    HashEnter p H I start entry depth bytes s → fee ≤ H.room s.mem →
    (∀ t, Back s t → (∀ i < wide, t.mem (s.regs 2 + word 8 + word i) =
        ((hash bytes).getD i 0).toBitVec) →
      GoSpent H (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem t.mem → Served p lib out t) →
    Served p lib out s

/-- The allocator returns a new array of `wide` bytes for the type at `type`. -/
def ArrayRoutine (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (type : Word) (wide : Nat) : Prop :=
  ∀ (s : State) (depth : Nat) (out : State → Prop), s.pc = btcdRV64NewObjectTrampolineBase →
    s.regs 1 &&& ~~~1 = s.regs 1 → GoFrame p H ⟨s.regs 2, depth, 64⟩ (s.regs 27) I start s.mem →
    s.regs 10 = type → H.charge wide ≤ H.room s.mem →
    (∀ t, Back s t → Span p.readable (t.regs 10) wide → Span p.writable (t.regs 10) wide →
      (∀ i < wide, ¬H.live s.mem (t.regs 10 + word i)) →
      (∀ i < wide, H.live t.mem (t.regs 10 + word i)) →
      GoSpent H (s.regs 2) [(s.regs 2 + word 8, 8)] (H.charge wide) s.mem t.mem →
      Served p lib out t) →
    Served p lib out s

end BtcLean.Impl.ISA.RV64
