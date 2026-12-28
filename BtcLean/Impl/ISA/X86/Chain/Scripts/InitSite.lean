import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Connect.TxFit
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The call of `PrecomputedTransactionData::Init<CTransaction>` on x86-64

  The data object is at RDI, the transaction is at RSI and the vector of spent
  outputs is at RDX. `CheckInputScripts` passes a fresh object, one output for
  each input, and no `force`, which is the low byte of RCX.

  Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt outputRanges TxAt TxFit)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of `Init` with a fresh data object and the outputs `coins` that the
transaction spends. The block of the outputs is at `b`, and `outs` gives the
bytes and the address of each script. -/
structure InitSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (r : Nat → Word) (tx : Tx) (coins : List Coin) (b : Word)
    (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The guard for the stack and the byte functions. -/
  host : Host p lib fs
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 65544#64, 65544)
  /-- The place of the return address. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 65544#64) 65552
  /-- The program may use the data object. -/
  data : Owned (reads p) (writes p) 8 (r 7, 296)
  /-- It is in use. -/
  dataTaken : H.Owned m (r 7) 296
  /-- It is fresh. -/
  fresh : Zeros m (r 7) 296
  /-- The transaction. -/
  object : TxAt (user p) (r 6) tx m
  /-- Its sizes. -/
  fit : TxFit tx
  /-- The program may use the header of the vector. -/
  header : Owned (reads p) (writes p) 8 (r 2, 24)
  /-- It is in use. -/
  headerTaken : H.Owned m (r 2) 24
  /-- The vector starts at `b`. -/
  first : readLE m (r 2) 8 = b
  /-- It has one record of 40 bytes for each input. -/
  last : readLE m (r 2 + 8#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- It has no more capacity. -/
  capacity : readLE m (r 2 + 16#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- There is one coin for each input. -/
  count : coins.length = tx.body.inputs.val.length
  /-- The records have the scripts in blocks of their own. -/
  spent : OutputsAt (user p) H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The argument `force` is false. -/
  unforced : (r 1).setWidth 8 = 0#8
  /-- The writable ranges are apart from each other. -/
  gaps : ((r 4 - 65544#64, 65552) :: (r 7, 296) :: (r 2, 24) ::
    outputRanges b outs).Pairwise Apart

end BtcLean.Impl.ISA.X86.Chain
