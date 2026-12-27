import BtcLean.Impl.ISA.RV64.Parse.CopyWord

/-!
  # What the hashes of a new transaction need in Core on RV64

  The constructor of a transaction calls two functions for its hashes. They
  read the parts of the object. Their stack and the place for the hash are not
  among the finished bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Chain Wide

/-- What the second and the third call need. The bytes of `set` are finished. -/
structure TakeHash (p : Permissions) (r : Nat → Word) (set : Word → Prop) (o : Nat)
    (tx : Tx) (heap : Memory) : Prop where
  /-- The parts of the object. -/
  body : BodyAt (shut p set) (r 10) tx heap
  /-- The stack is not finished. -/
  one : ∀ y, Hits (r 2 - 48#64 - 4528#64, 4528) y → ¬set y
  /-- Neither is the place of the hash. -/
  two : ∀ y, Hits (r 10 + BitVec.ofNat 64 o, 32) y → ¬set y

end BtcLean.Impl.ISA.RV64.Parse
