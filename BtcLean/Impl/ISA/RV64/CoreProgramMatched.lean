import BtcLean.Impl.ISA.RV64.CoreFrameState

/-!
  # The return of IsWitnessProgram after a match on RV64

  Checked claims:
  * The definition states what the caller sees: the version, and the vector
    with a new block that holds the program.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked

/-- The stack that a call uses. -/
def matchShape : FrameShape := ⟨4096, 96⟩

/-- What the function writes for its caller: the vector and the version. -/
def matchRest (vec dst : Word) : List (Word × Nat) := [(vec, 24), (dst, 4)]

/-- The state after a match. -/
structure ProgramMatched (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (sp vec dst back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (k version : Nat) (program : List UInt8) (new : Word) (v : State) :
    Prop where
  /-- The return. -/
  site : CallSite (sp + 96#64) g back v
  /-- The return value. -/
  value : v.regs 10 = 1
  /-- The version. -/
  version : readLE v.mem dst 4 = word version
  /-- The block is not null. -/
  nonzero : new ≠ 0
  /-- The start of the vector. -/
  first : readLE v.mem vec 8 = new
  /-- Its end. -/
  last : readLE v.mem (vec + 8#64) 8 = new + word program.length
  /-- The end of its storage. -/
  stop : readLE v.mem (vec + 16#64) 8 = new + word program.length
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage. -/
  work : HeapWork H S base v.mem ((new, program.length) :: mine) k
  /-- What has changed. -/
  trail : ∃ news, HeapTrail H (matchShape.range sp :: matchRest vec dst) start v.mem news ∧
    (new, program.length) ∈ news

end BtcLean.Impl.ISA.RV64.CoreScriptHash
