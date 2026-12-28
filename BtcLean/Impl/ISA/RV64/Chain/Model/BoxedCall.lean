import BtcLean.Impl.ISA.RV64.Chain.Model.Extend
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.BlockContextCode
import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.SanityCode
import BtcLean.Impl.ISA.RV64.Chain.SanityLibs
import BtcLean.Impl.ISA.RV64.Chain.WitnessCode
import BtcLean.Impl.ISA.RV64.Chain.WitnessLibs

/-!
  # A call with a btcutil.Block in the simple program or in another one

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
    (a lim : Word) (limit e : Nat) (more : List (BitVec 8)) (spill depth cost : Nat)
    (G : Program := simple) : Prop where
  /-- The functions are loaded. -/
  code : SanityCode G S.start
  /-- The program meets all contracts, for each address of the clock. -/
  libs : ∀ p : Word, SanityLibs G S sets p (· = p.toNat % 2 ^ 40)
  /-- The functions for the witness commitment are loaded. -/
  witnessCode : WitnessCode G S.start
  /-- The program meets the contracts for the witness commitment. -/
  witnessLibs : WitnessLibs G S
  /-- The functions for a block behind other blocks are loaded. -/
  contextCode : BlockContextCode G S.start
  /-- The program meets the contracts for these functions. -/
  contextLibs : BlockContextLibs G S
  /-- The logger. -/
  logger : Logger G S 0xa77560#64 0x5de560#64 logObject 0x2bb4a0#64
  /-- No input lies at the address zero. -/
  null : ¬S.I 0#64
  /-- The function can start. -/
  ready : Ready G S r S.start ([(r 2 + 8#64, spill)] ++ boxCells bs) []
    (G.deep + depth) cost
  /-- It can also start if it writes up to a page behind its inputs. -/
  behind : ∀ n ≤ 0x1000, Ready G S r S.start
    ([(r 2 + 8#64, spill), (BitVec.ofNat 64 (e + more.length), n)] ++ boxCells bs) []
    (G.deep + depth) cost
  /-- It can also start if it writes up to a page at another fixed place. -/
  page : ∀ n ≤ 0x1000, Ready G S r S.start
    ([(r 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) [] (G.deep + depth) cost
  /-- The caches are not on the stack. -/
  off : ∀ s ∈ boxCells bs, Off G s
  /-- The page behind the inputs is zero. -/
  zero : ∀ x, Hits (BitVec.ofNat 64 (e + more.length), 0x1000) x → S.start x = 0
  /-- It has words if the inputs end at a multiple of eight. -/
  words : (e + more.length) % 8 = 0 → ∀ n ≤ 0x1000,
    Owned G.p.readable G.p.writable 8 (BitVec.ofNat 64 (e + more.length), n)
  /-- The place for its arguments. -/
  args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, spill)
  /-- The block. -/
  box : BlockBoxAt G S a b
  /-- The addresses of the transactions. -/
  links : ∀ i < b.txs.val.length,
    bs[i]? = some (S.data (S.data (a + 72#64) + BitVec.ofNat 64 (8 * i)))
  /-- The caches are empty. -/
  caches : List.Forall₂ (Caches G S.start []) bs b.txs.val
  /-- The limit. -/
  max : ∃ d len cap, BigAt G S lim d len cap limit
  /-- The other inputs. -/
  rest : Holds S e more
  /-- All code and all constants of the model are inputs. -/
  base : ∃ l : Array (BitVec 8), l.size ≤ 0x100000 ∧ Extend (given (parts l)) S ∧
    Frozen access (first (parts l)) S.start

end BtcLean.Impl.ISA.RV64.Chain.Model
