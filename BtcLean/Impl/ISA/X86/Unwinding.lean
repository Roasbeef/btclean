import BtcLean.Impl.ISA.UnwindTable
import BtcLean.Impl.ISA.X86.CheckedBlock

/-!
  # The way of an exception through x86-64 frames

  The runtime starts at the call that threw. As long as the function around
  the call does not catch the exception, it restores the registers that this
  function has saved and goes on at the call in its caller.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The number of a register in the machine, from its DWARF number. The
return address has the DWARF number 16. -/
def dwarfRegister : Nat → Nat
  | 1 => 2
  | 2 => 1
  | 4 => 6
  | 5 => 7
  | 6 => 5
  | 7 => 4
  | j => j

/-- The register `j` of the caller of a frame that ends at `top`. A
register without a slot has not been changed. -/
def callerRegister (m : Memory) (top : Word) (saved : List (Nat × Nat)) (g : Nat → Word)
    (j : Nat) : Word :=
  if j = 4 then top else
    match saved.find? fun s => dwarfRegister s.1 = j with
    | some s => readLE m (top - BitVec.ofNat 64 s.2) 8
    | none => g j

/-- The place where an exception is caught, and the registers there. The
exception comes from a call that would return to `back` with the registers
`g`. At most `n` frames are searched. A function that wants to clean up
before the exception goes on is not covered. -/
def unwind (tables : List Unwind.Entry) (m : Memory) :
    Nat → Word → (Nat → Word) → Option (Word × (Nat → Word))
  | 0, _, _ => none
  | n + 1, back, g =>
    match tables.findSome? fun e : Unwind.Entry => e.row back.toNat with
    | some (Unwind.Landing.all pad, now) => some (BitVec.ofNat 64 pad,
        fun j => if j = 4 then g 4 + BitVec.ofNat 64 now.args else g j)
    | some (Unwind.Landing.up, now) =>
      let top := g (dwarfRegister now.base) + BitVec.ofNat 64 now.offset
      match now.saved.lookup 16 with
      | some slot => unwind tables m n (readLE m (top - BitVec.ofNat 64 slot) 8)
          (callerRegister m top now.saved g)
      | none => none
    | _ => none

end BtcLean.Impl.ISA.X86
