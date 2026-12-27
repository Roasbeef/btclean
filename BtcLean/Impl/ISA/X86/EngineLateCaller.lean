import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.EngineLateRun
import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # A caller of NewEngine without cached hashes on x86-64

  A caller can pass a nil pointer for the cached hashes. If NewEngine then finds
  a witness program, it computes the hashes. btcd's block validation passes nil
  for every transaction without witness data. An input of such a transaction can
  still spend a witness program, with an empty witness. Execute later refuses
  this for version 0 and for Taproot, and it accepts it for a later version.

  `HashesLate` states what such a caller provides: a fetcher for the spent
  outputs, the services of the two functions that NewEngine calls, and enough
  heap and stack.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.X86.Loop (Arrival)
open BtcLean.Serialize

/-- What the caller provides if it passes no cached hashes. NewEngine then asks the fetcher for the
spent outputs `outs`. After this, `room` bytes of the heap must be left. -/
structure HashesLate (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory)
    (r : Nat → Word) (f : Flags) (old fs : Word) (outs : List TxOut)
    (e fee most dear bulk : Nat) (method : Word) (answer : OutPoint → Option TxOut) : Prop where
  /-- The pointer to the hashes is nil. -/
  nil : r 10 = 0
  /-- The code, the fetcher and the services of the two functions that NewEngine calls. -/
  supplies : HashSupplies p lib H I m e fee most dear bulk (r 7) (readLE m (old + 208#64) 8)
    (readLE m (old + 216#64) 8) method answer outs
  /-- The stack is large enough. -/
  deep : e + 616 ≤ a.depth ∧ 48 ≤ e
  /-- The stack area of the caller holds the arguments of NewEngine. -/
  top : 152 ≤ a.top
  /-- After the allocations of NewEngine, the heap and the stack are ready. The inputs still have
  their values then. -/
  later : ∀ vm pair main alt s w, ViaStacks p live respond old fs vm pair main alt r f m s →
    Rest p respond s w → (∀ x, I x → w.mem x = m x) →
      Arrival p H a (r 14) I vm pair main alt w.mem ∧
        lateCost H fee dear outs.length (TxRead.count m (r 7 + 32)) + room ≤ H.room w.mem

end BtcLean.Impl.ISA.X86.NewEngine
