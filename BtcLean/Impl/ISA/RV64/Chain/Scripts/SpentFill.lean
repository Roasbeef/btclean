import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewModel
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRegs
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptSaved
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# The loop that fills the spent outputs

The vector for the spent outputs has room for one record per input. The loop writes one record in
each round. A call for a coin may change the memory of the view. A long script gets a new block.

Checked claims:

* `SpentFill` states what holds after `j` rounds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

/-- The blocks of the scripts of the records `outs`. -/
abbrev scriptBlocks (outs : List (List UInt8 × Word)) : List (Word × Nat) :=
  outs.flatMap fun out => scriptBlock out.2 out.1.length

/-- The loop is at its head with `j` records, the view ranges `F'` and the memory `mm`. The vector
is at `b` and the first input at `begin_`. -/
structure SpentFill (p : Permissions) (lib : Library) (H : Heap (Data p)) (V : CoinView p H)
    (cell : Word) (r : Nat → Word) (flags : Flags) (utxos : UtxoSet) (coins : List Coin)
    (F : List (Word × Nat)) (m : Memory) (b begin_ : Word) (j : Nat)
    (outs : List (List UInt8 × Word)) (F' : List (Word × Nat)) (u : Nat → Word) (mm : Memory) :
    Prop where
  /-- The registers of the function. -/
  regs : ScriptRegs r u
  /-- The next input. -/
  u8 : u 8 = begin_ + BitVec.ofNat 64 (104 * j)
  /-- The vector. -/
  u20 : u 20 = r 2 - 632#64
  /-- The largest size of a script inside its object. -/
  u24 : u 24 = 28#64
  /-- The end of the inputs. -/
  u25 : u 25 = begin_ + BitVec.ofNat 64 (104 * coins.length)
  /-- The mark of a spent coin. -/
  u26 : u 26 = 18446744073709551615#64
  /-- The frame. -/
  saved : ScriptSaved p lib cell r flags mm
  /-- The read-only memory. -/
  same : Frozen p m mm
  /-- The first record. -/
  first : readLE mm (r 2 - 632#64) 8 = b
  /-- The end of the records. -/
  last : readLE mm (r 2 - 624#64) 8 = b + BitVec.ofNat 64 (40 * j)
  /-- The end of the block. -/
  capacity : readLE mm (r 2 - 616#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- The address of the object for a script check. -/
  check : readLE mm (r 2 - 728#64) 8 = r 2 - 384#64
  /-- The block of the vector. -/
  live : H.block mm b (40 * coins.length)
  /-- It is not at the null address. -/
  nonzero : b ≠ 0#64
  /-- The program may use it. -/
  own : Owned p.readable p.writable 8 (b, 40 * coins.length)
  /-- It was not in use at the start. -/
  early : Unused H m (b, 40 * coins.length)
  /-- It is in use now. -/
  taken : H.Owned mm b (40 * coins.length)
  /-- The view is apart from it. -/
  off : ∀ f ∈ F', Apart f (b, 40 * coins.length)
  /-- There is one record for each round. -/
  count : outs.length = j
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = (coins.take j).map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ i, ∀ lt : i < coins.length, i < j →
    readLE mm (b + BitVec.ofNat 64 (40 * i)) 8 = coins[i].output.value.toBitVec
  /-- The records have the scripts. -/
  rows : ∀ i, ∀ lt : i < outs.length,
    TempScript p H (b + BitVec.ofNat 64 (40 * i + 8)) outs[i].1 outs[i].2 mm
  /-- The blocks of the scripts. -/
  blocks : ∀ q ∈ scriptBlocks outs,
    q.1 ≠ 0#64 ∧ Gained H m F q ∧ H.Owned mm q.1 q.2 ∧ ∀ f ∈ F', Apart f q
  /-- All blocks are apart from each other. -/
  gaps : ((b, 40 * coins.length) :: scriptBlocks outs).Pairwise Apart
  /-- The view. -/
  view : V.holds (r 12) utxos F' mm
  /-- Its new ranges were not in use outside the old ones. -/
  spread : Spread H m F F'
  /-- The changes and the cost. -/
  since : Through H (V.room (r 12)) F [scriptStack r]
    (units (40 * coins.length) + j * (V.cost + 1)) m mm

end BtcLean.Impl.ISA.RV64.Chain
