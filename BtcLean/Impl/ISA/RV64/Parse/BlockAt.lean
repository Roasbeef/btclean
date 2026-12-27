import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Parse.Tighter

/-!
  # Blocks in Core's memory on RV64

  A `CBlock` starts with the 80 bytes of the header. The vector of shared
  pointers to its transactions is behind them.

  Checked claims:
  * `Tighter.block`: the object needs no writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Chain Wide

/-- A block object. -/
structure BlockAt (p : Permissions) (a : Word) (x : BtcLean.Block) (m : Memory) : Prop where
  /-- The header. -/
  header : HeaderAt p a x.header m
  /-- The transactions. -/
  txs : TxsAt p (a + 80#64) x.txs.val m

variable {p q : Permissions} {a : Word} {m : Memory}

/-- The object needs no writable bytes. -/
theorem Tighter.block {x : BtcLean.Block} (t : Tighter p q) (h : BlockAt p a x m) :
    BlockAt q a x m :=
  ⟨{ h.header with object := t.given h.header.object }, t.vector (fun _ _ => t.txRef) h.txs⟩

end BtcLean.Impl.ISA.RV64.Parse
