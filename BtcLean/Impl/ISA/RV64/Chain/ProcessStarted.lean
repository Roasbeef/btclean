import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCells
import BtcLean.Impl.ISA.RV64.Chain.Go.NewInputs
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant
import BtcLean.Impl.ISA.RV64.Chain.HoldNext
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.ProcessSlots

/-!
  # The state behind the call for the hash in btcd's ProcessBlock

  The function has the lock, and X10 points to the hash of the block. The hash is an input. If
  the function has made the object of the hash, then the rest of the function has this input in
  addition.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function started as `H` with the inputs `S`. It now runs as `H'` with the inputs `S'`,
which have the objects `N` in addition. It returns to `back`. It reads the ranges `ks`, which it
has not changed. -/
structure ProcessStarted (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (s : BestStore) (t : Word) (W : Word → Word) (c : CoinState) (depth e : Nat)
    (back x fl : Word) (B : BtcLean.Block) (j : Nat) (ks : List (Word × Nat)) (S' : Given)
    (N : List (Word × Nat)) (H' : HoldSite) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The new inputs. -/
  inputs : NewInputs G H.entry.mem S S' N
  /-- The return of the rest is the return of the function. -/
  next : HoldNext G H H'.entry H'.old
  /-- Bytes in use stay in use. -/
  live : ∀ a, G.heap.live H.entry.mem a → G.heap.live H'.entry.mem a
  /-- The BlockChain, its index, its view and the stack pointer are the same. -/
  same : H'.b = H.b ∧ H'.i = H.i ∧ H'.v = H.v ∧ H'.sp = H.sp
  /-- The memory at the start of the next part. -/
  base : H'.base = heap
  /-- The frame, the best chain and the fields of the block that change. -/
  run : HoldRun G V C S' H' ((x + 8#64, 64) :: processFrame H') [] s t (C.after c.chain).headers W
    c depth e q heap
  /-- The local variables. The variable for the flags has no value yet. -/
  slots : ∃ z, ProcessSlots H'.sp back H'.b x z heap
  /-- The flags are still the argument. -/
  flags : readLE heap (H'.sp + 240#64) 4 = fl
  /-- The function has the lock. -/
  taken : LockAt heap (H'.b + 124#64) 1#64 0xc0000000#64 0#64
  /-- The fields of the block. -/
  cells : BlockCells G S' heap [] x B j
  /-- The hash of the block. -/
  text : Text G S' (q 10) B.header.hash.bytes
  /-- The function has not changed the ranges that it reads. -/
  quiet : ∀ r ∈ ks, Same r H.entry.mem heap
  /-- It may write them. -/
  grants : Grants G S' H' ks
  /-- It has got them from its caller. -/
  old : ∀ r ∈ ks, r ∈ H'.old
  /-- So it has got the fields of the block. -/
  held : (x + 8#64, 64) ∈ H'.old

end BtcLean.Impl.ISA.RV64.Chain
