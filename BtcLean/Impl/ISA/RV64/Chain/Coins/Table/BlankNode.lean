import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpentAt

/-!
# A new node of a coin cache

The constructor of `CCoinsCacheEntry` makes a spent coin with an empty script and without flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide

/-- The node at `x` has the outpoint `o` and an empty entry. -/
structure BlankNode (p : Permissions) (x : Word) (o : OutPoint) (m : Memory) : Prop where
  /-- The outpoint. -/
  key : OutPointAt p (x + 8#64) o m
  /-- The flags. -/
  flags : readLE m (x + 64#64) 8 = 0#64
  /-- The coin is spent. -/
  spent : SpentAt (x + 72#64) m
  /-- The height and the coinbase bit. -/
  code : readLE m (x + 112#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
