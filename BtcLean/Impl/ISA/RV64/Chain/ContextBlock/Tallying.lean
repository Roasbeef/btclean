import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Closing

/-!
  # The loops over the sizes in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The start of the loop over the sizes with or without witnesses. -/
def tallyHead : Bool → Word
  | false => coreRV64ContextualCheckBlockBase + 800#64
  | true => coreRV64ContextualCheckBlockBase + 862#64

/-- The end of the loop. -/
def tallyExit : Bool → Word
  | false => coreRV64ContextualCheckBlockBase + 818#64
  | true => coreRV64ContextualCheckBlockBase + 878#64

/-- The register with the place in the vector. -/
def tallyCursor : Bool → Nat
  | false => 18
  | true => 8

/-- The register with the address of the counting stream. -/
def tallyBase : Bool → Nat
  | false => 22
  | true => 18

/-- The registers that the loop keeps. -/
def tallyKept : Bool → List Nat
  | false => [8, 19, 22, 23]
  | true => [18, 19, 22]

/-- The counting stream. -/
def tallyStream (r : Nat → Word) : Bool → Word
  | false => r 2 - 720#64
  | true => r 2 - 736#64

/-- Its counter. -/
def tallyCounter (r : Nat → Word) : Bool → Word
  | false => r 2 - 752#64
  | true => r 2 - 744#64

/-- The state in the loop. The counting stream is on the stack. -/
structure Tallying (allow : Bool) (p : Permissions) (lib : Library) (H : Heap (Data p))
    (cell : Word) (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) :
    Prop extends Closing p lib H cell c r m u heap where
  /-- The stream. -/
  stream : u (tallyBase allow) = tallyStream r allow
  /-- The stream leads to its counter. -/
  target : readLE heap (tallyStream r allow + 8#64) 8 = tallyCounter r allow

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
