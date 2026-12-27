import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.SanityCode
import BtcLean.Impl.ISA.RV64.Chain.SanityLibs
import BtcLean.Impl.ISA.RV64.Chain.WitnessCode
import BtcLean.Impl.ISA.RV64.Chain.WitnessLibs

/-!
  # A call with a btcutil.Block in the simple program

  The caller has a block with its btcutil.Tx structures, a limit for the proof
  of work and other inputs. `exists_boxed` shows that there is such a memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack besides that
of the library, and room for `cost` bytes on the heap. The btcutil.Block is at `a`, the
limit at `lim` and the bytes `more` at `e`. -/
structure BoxedCall (S : Given) (r : Nat → Word) (bs : List Word) (b : BtcLean.Block)
    (a lim : Word) (limit e : Nat) (more : List (BitVec 8)) (spill depth cost : Nat) : Prop where
  /-- The functions are loaded. -/
  code : SanityCode simple S.start
  /-- The program meets all contracts, for each address of the clock. -/
  libs : ∀ p : Word, SanityLibs simple S sets p (· = p.toNat % 2 ^ 40)
  /-- The functions for the witness commitment are loaded. -/
  witnessCode : WitnessCode simple S.start
  /-- The program meets the contracts for the witness commitment. -/
  witnessLibs : WitnessLibs simple S
  /-- No input lies at the address zero. -/
  null : ¬S.I 0#64
  /-- The function can start. -/
  ready : Ready simple S r S.start ([(r 2 + 8#64, spill)] ++ boxCells bs) []
    (simple.deep + depth) cost
  /-- The place for its arguments. -/
  args : Owned simple.p.readable simple.p.writable 8 (r 2 + 8#64, spill)
  /-- The block. -/
  box : BlockBoxAt simple S a b
  /-- The addresses of the transactions. -/
  links : ∀ i < b.txs.val.length,
    bs[i]? = some (S.data (S.data (a + 72#64) + BitVec.ofNat 64 (8 * i)))
  /-- The caches are empty. -/
  caches : List.Forall₂ (Caches simple S.start []) bs b.txs.val
  /-- The limit. -/
  max : ∃ d len cap, BigAt simple S lim d len cap limit
  /-- The other inputs. -/
  rest : Holds S e more

end BtcLean.Impl.ISA.RV64.Chain.Model
