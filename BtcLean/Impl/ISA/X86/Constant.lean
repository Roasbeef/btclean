import BtcLean.Impl.ISA.X86.Session

/-!
  # Read-only data of the binary on x86-64

  Tables and texts of the binary lie outside the stack and the heap blocks
  of a routine.

  Checked claims:
  * Such data keeps its value while the routine works.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The bytes `image` lie at `a`, apart from the stack `S`. -/
structure Constant (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (a : Word) (image : Array (BitVec 8)) : Prop where
  /-- The contents. -/
  mapped : Mapped a image base
  /-- They can be read. -/
  read : UserSpan p.readable a image.size
  /-- They are in use. -/
  owned : H.Owned base a image.size
  /-- They are not on the stack. -/
  away : Apart S (a, image.size)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory} {a : Word}
  {image : Array (BitVec 8)} {mine : List (Word × Nat)} {k : Nat}

/-- The data has its value at every later point. -/
theorem Constant.now (h : Constant p H S base a image) (work : HeapWork H S base m mine k) :
    Mapped a image m :=
  work.keeps.mapped h.owned (Clear.apart (r := (a, image.size))
    (List.forall_mem_singleton.mpr h.away)) h.mapped

end BtcLean.Impl.ISA.X86
