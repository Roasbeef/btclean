import BtcLean.Impl.ISA.LoopArrival
import BtcLean.Impl.ISA.RV64.EngineLateRun
import BtcLean.Impl.ISA.RV64.EngineReached

/-!
  # A caller of NewEngine without cached hashes on RV64

  A caller can pass a nil pointer for the cached hashes. If NewEngine then finds
  a witness program, it computes the hashes. btcd's block validation passes nil
  for every transaction without witness data. An input of such a transaction can
  still spend a witness program, with an empty witness. Execute later refuses
  this for version 0 and for Taproot, and it accepts it for a later version.

  `HashesLate` states what such a caller provides: a fetcher for the spent
  outputs, the services of the two functions that NewEngine calls, and enough
  heap and stack.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Serialize

/-- What the caller provides if it passes no cached hashes. NewEngine then asks the fetcher for the
spent outputs `outs`. After this, `room` bytes of the heap must be left. -/
structure HashesLate (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory)
    (r : Nat → Word) (old script len cap : Word) (outs : List TxOut) (e fee most : Nat)
    (method : Word) (answer : OutPoint → Option TxOut) : Prop where
  /-- The pointer to the hashes is nil. -/
  nil : r 17 = 0
  /-- The code, the fetcher and the services of the two functions that NewEngine calls. -/
  supplies : HashSupplies p lib H I m e fee most (r 13) (r 9) (r 18) method answer outs
  /-- The stack is large enough. -/
  deep : e + 616 ≤ a.depth ∧ 40 ≤ e
  /-- The stack area of the caller holds the arguments of NewEngine. -/
  top : 136 ≤ a.top
  /-- Every memory with room for Execute has a valid cache of type assertions. -/
  cached : ∀ heap, room ≤ H.room heap → writerAssert.Cached p H heap
  /-- When NewEngine has stored a witness program, the heap and the stack are ready. -/
  later : ∀ hash g vm pair main alt s,
    Reached hash g p live respond old vm pair main alt r m script len cap s →
      Arrival p H a (r 27) I vm pair main alt s.mem ∧
        lateCost H fee outs.length (TxRead.count m (r 13 + 32)) + room ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64.NewEngine
