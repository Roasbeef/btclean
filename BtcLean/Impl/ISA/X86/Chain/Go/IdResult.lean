import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The result of a cached hash in btcd on x86-64

  The methods Hash and WitnessHash of btcutil.Tx return a pointer to a cached hash.
  They may allocate the hash and the answer whether there are witnesses.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Fresh Caches)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function has returned a pointer to the hash `h` for the structure at `b`. The new
objects are `new`. -/
structure IdResult (G : Program) (m : Memory) (hs : List (Word × Nat)) (b : Word) (tx : Tx)
    (h : Hash256) (new : List (Word × Nat)) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The new objects are new. -/
  fresh : ∀ s ∈ new, Fresh G.base m heap [] s
  /-- The caches are right. -/
  caches : Caches G.base heap (hs ++ new) b tx
  /-- The result is one of the objects. -/
  mem : (q 0, 32) ∈ hs ++ new
  /-- It can be read. -/
  shown : Shown (reads G.p) 1 (q 0, 32)
  /-- It has the hash. -/
  value : Symbolic.Bytes heap (q 0) h.bytes

end BtcLean.Impl.ISA.X86.Go
