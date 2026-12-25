import BtcLean.Impl.ISA.LeafGiven

/-!
  # The signature hash of a tapscript before the leaf is known

  The transaction and the spent outputs are in memory before btcd looks at the witness.
  The leaf hash and the annex come later.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (engineArgs)
open BtcLean.Script (SpendContext)

/-- The memory `m` holds the transaction of a spend, its spent outputs and the arguments of
the BIP341 signature hash. The engine is at `vm`. -/
structure LeafBase (p : Permissions) (I : Word → Prop) (m : Memory) (vm : Word)
    (spend : SpendContext) (most : Nat) : Prop where
  /-- The fields of the engine from the index of the input to the slice of the
  spent outputs. -/
  fields : Span (Seen p I) (vm + 72) 56
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The memory holds the transaction of the spend. -/
  body : spend.tx.body = TxRead.body m (vm + 8)
  /-- The arguments of the signature hash, for every hash type. -/
  hash : ∀ kind, Taproot.Given p I m (engineArgs m vm kind) kind spend.index spend.spentOutputs most
  /-- The services accept every stack item. -/
  most : 520 ≤ most

end BtcLean.Impl.ISA.Loop
