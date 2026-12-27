import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache
import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.X86.Chain.BlockContextCode
import BtcLean.Impl.ISA.X86.Chain.BlockContextLibs
import BtcLean.Impl.ISA.X86.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.X86.Chain.Model.Library
import BtcLean.Impl.ISA.X86.Chain.Model.Logging
import BtcLean.Impl.ISA.X86.Chain.SanityCode
import BtcLean.Impl.ISA.X86.Chain.SanityLibs

/-!
  # A call with a btcutil.Block in the simple program on x86-64

  The caller has a block with its btcutil.Tx structures, a limit for the proof
  of work and other inputs. `exists_boxed` shows that there is such a memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds logObject)
open BtcLean.Impl.ISA.RV64.Go (BigAt Caches Given boxCells)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack besides that
of the library, and room for `cost` bytes on the heap. The btcutil.Block is at `a`, the
limit at `lim` and the bytes `more` at `e`. -/
structure BoxedCall (S : Given) (r : Nat → Word) (bs : List Word) (b : BtcLean.Block)
    (a lim : Word) (limit e : Nat) (more : List (BitVec 8)) (spill depth cost : Nat) : Prop where
  /-- The functions for checkBlockSanity are loaded. -/
  code : SanityCode simple S.start
  /-- The program meets all contracts, for each address of the clock. -/
  libs : ∀ p : Word, SanityLibs simple S sets p (· = p.toNat % 2 ^ 40)
  /-- The functions for a block behind other blocks are loaded. -/
  contextCode : BlockContextCode simple S.start
  /-- The program meets the contracts for these functions. -/
  contextLibs : BlockContextLibs simple S
  /-- The logger. -/
  logger : Logger simple S 0xfb1620#64 logTable logObject 0x77d420#64
  /-- No input lies at the address zero. -/
  null : ¬S.I 0#64
  /-- All inputs have small addresses. -/
  low : ∀ x, S.I x → x.toNat < 0x20000000
  /-- The function can start. -/
  ready : Ready simple S r S.start ([(r 4 + 8#64, spill)] ++ boxCells bs) []
    (simple.deep + depth) cost
  /-- It can also start if it writes up to a page behind its inputs. -/
  behind : ∀ n ≤ 0x1000, Ready simple S r S.start
    ([(r 4 + 8#64, spill), (BitVec.ofNat 64 (e + more.length), n)] ++ boxCells bs) []
    (simple.deep + depth) cost
  /-- The page behind the inputs is zero. -/
  zero : ∀ x, Hits (BitVec.ofNat 64 (e + more.length), 0x1000) x → S.start x = 0
  /-- It has words if the inputs end at a multiple of eight. -/
  words : (e + more.length) % 8 = 0 → ∀ n ≤ 0x1000,
    Owned (reads simple.p) (writes simple.p) 8 (BitVec.ofNat 64 (e + more.length), n)
  /-- The place for its arguments. -/
  args : Owned (reads simple.p) (writes simple.p) 8 (r 4 + 8#64, spill)
  /-- The block. -/
  box : BlockBoxAt simple S a b
  /-- The addresses of the transactions. -/
  links : ∀ i < b.txs.val.length,
    bs[i]? = some (S.data (S.data (a + 72#64) + BitVec.ofNat 64 (8 * i)))
  /-- The caches are empty. -/
  caches : List.Forall₂ (Caches simple.base S.start []) bs b.txs.val
  /-- The limit. -/
  max : ∃ d len cap, BigAt simple.base S lim d len cap limit
  /-- The other inputs. -/
  rest : Holds S e more

end BtcLean.Impl.ISA.X86.Chain.Model
