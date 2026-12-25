import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.UnwindTable

/-!
  # The way of an exception through RV64 frames

  The runtime starts at the call that threw. As long as the function around
  the call does not catch the exception, it restores the registers that this
  function has saved and goes on at the call in its caller. On RV64 the DWARF
  number of a register is its machine number. X1 holds the return address
  and X2 is the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The register `j` of the caller of a frame that ends at `top`. A
register without a slot has not been changed. -/
def callerRegister (m : Memory) (top : Word) (saved : List (Nat × Nat)) (g : Nat → Word)
    (j : Nat) : Word :=
  if j = 2 then top else
    match saved.lookup j with
    | some slot => readLE m (top - BitVec.ofNat 64 slot) 8
    | none => g j

/-- The place where an exception is caught, and the registers there. The
exception comes from a call that would return to `back` with the registers
`g`. At most `n` frames are searched. A function that wants to clean up
before the exception goes on is not covered, nor is one that keeps its return
address in a register. -/
def unwind (tables : List Unwind.Entry) (m : Memory) :
    Nat → Word → (Nat → Word) → Option (Word × (Nat → Word))
  | 0, _, _ => none
  | n + 1, back, g =>
    match tables.findSome? fun e : Unwind.Entry => e.row back.toNat with
    | some (Unwind.Landing.all pad, now) => some (BitVec.ofNat 64 pad,
        fun j => if j = 2 then g 2 + BitVec.ofNat 64 now.args else g j)
    | some (Unwind.Landing.up, now) =>
      let top := g now.base + BitVec.ofNat 64 now.offset
      match now.saved.lookup 1 with
      | some slot => unwind tables m n (readLE m (top - BitVec.ofNat 64 slot) 8)
          (callerRegister m top now.saved g)
      | none => none
    | _ => none

end BtcLean.Impl.ISA.RV64.CoreSpend
