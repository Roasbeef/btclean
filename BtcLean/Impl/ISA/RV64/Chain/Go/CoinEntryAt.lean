import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # One entry of a coin view or of the coin cache in btcd's memory

  A UtxoEntry has 40 bytes: the amount, the slice of the script, the height and one byte with
  flags. No function changes a script.

  Checked claims:
  * `CoinEntryAt.same`: an entry stays while its memory does.
  * `Extends.coinEntry`: more inputs keep an entry.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The flags of an entry in one byte. -/
def flagByte (e : CoinEntry) : Nat :=
  (if e.coin.provenance.coinbase then 1 else 0) + (if e.spent then 2 else 0) +
    (if e.modified then 4 else 0) + if e.fresh then 8 else 0

/-- The structure at `a` is this entry. -/
structure CoinEntryAt (G : Program) (S : Given) (m : Memory) (a : Word) (e : CoinEntry) :
    Prop where
  /-- The address is not nil. -/
  some : a ≠ 0#64
  /-- The structure can be written. -/
  cells : Owned G.p.readable G.p.writable 8 (a, 40)
  /-- The amount. -/
  amount : readLE m a 8 = BitVec.ofNat 64 e.coin.output.value.toNat
  /-- The script. -/
  script : Text G S (readLE m (a + 8#64) 8) e.coin.output.scriptPubKey.code.val
  /-- Its length. -/
  len : readLE m (a + 16#64) 8 = BitVec.ofNat 64 e.coin.output.scriptPubKey.code.val.length
  /-- The capacity of its slice. -/
  room : ∃ c, readLE m (a + 24#64) 8 = BitVec.ofNat 64 c ∧
    e.coin.output.scriptPubKey.code.val.length ≤ c ∧ c < 2 ^ 63
  /-- The height of the block. -/
  height : readLE m (a + 32#64) 4 = BitVec.ofNat 64 e.coin.provenance.height
  /-- It is a positive number of 32 bits or zero. -/
  low : e.coin.provenance.height < 2 ^ 31
  /-- The flags. -/
  flags : readLE m (a + 36#64) 1 = BitVec.ofNat 64 (flagByte e)

variable {G : Program} {S S' : Given} {m heap : Memory} {a : Word} {e : CoinEntry}

/-- An entry stays while its memory does. -/
theorem CoinEntryAt.same (h : CoinEntryAt G S m a e) (same : Same (a, 40) m heap) :
    CoinEntryAt G S heap a e where
  some := h.some
  cells := h.cells
  amount := (same.read (by region)).trans h.amount
  script := by rw [same.read (by region)]; exact h.script
  len := (same.read (by region)).trans h.len
  room := by rw [same.read (by region)]; exact h.room
  height := (same.read (by region)).trans h.height
  low := h.low
  flags := (same.read (by region)).trans h.flags

/-- More inputs keep an entry. -/
theorem Extends.coinEntry (x : Extends S S') (h : CoinEntryAt G S m a e) :
    CoinEntryAt G S' m a e :=
  { h with script := x.text h.script }

end BtcLean.Impl.ISA.RV64.Go
