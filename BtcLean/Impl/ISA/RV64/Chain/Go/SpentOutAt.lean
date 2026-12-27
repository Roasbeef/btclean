import BtcLean.Chainstate.Coin
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # One spent coin in btcd's memory

  A SpentTxOut has 40 bytes: the amount, the slice of the script, the height and the coinbase
  flag.

  Checked claims:
  * `SpentOutAt.same`: a coin stays while its memory does.
  * `SpentOutAt.copy`: a copy is the same coin.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` has this coin. -/
structure SpentOutAt (G : Program) (S : Given) (m : Memory) (a : Word) (c : Coin) : Prop where
  /-- The amount. -/
  amount : readLE m a 8 = BitVec.ofNat 64 c.output.value.toNat
  /-- The script. -/
  script : Text G S (readLE m (a + 8#64) 8) c.output.scriptPubKey.code.val
  /-- Its length. -/
  len : readLE m (a + 16#64) 8 = BitVec.ofNat 64 c.output.scriptPubKey.code.val.length
  /-- The capacity of its slice. -/
  room : ∃ n, readLE m (a + 24#64) 8 = BitVec.ofNat 64 n ∧
    c.output.scriptPubKey.code.val.length ≤ n ∧ n < 2 ^ 63
  /-- The height of the block. -/
  height : readLE m (a + 32#64) 4 = BitVec.ofNat 64 c.provenance.height
  /-- It is a positive number of 32 bits or zero. -/
  low : c.provenance.height < 2 ^ 31
  /-- The transaction is a coinbase. -/
  first : readLE m (a + 36#64) 1 = if c.provenance.coinbase then 1#64 else 0#64

variable {G : Program} {S : Given} {m heap : Memory} {a : Word} {c : Coin}

/-- A coin stays while its memory does. -/
theorem SpentOutAt.same (one : SpentOutAt G S m a c) (same : Same (a, 40) m heap) :
    SpentOutAt G S heap a c where
  amount := (same.read (by region)).trans one.amount
  script := by rw [same.read (by region)]; exact one.script
  len := (same.read (by region)).trans one.len
  room := by rw [same.read (by region)]; exact one.room
  height := (same.read (by region)).trans one.height
  low := one.low
  first := (same.read (by region)).trans one.first

/-- A copy is the same coin. -/
theorem SpentOutAt.copy {b : Word} (one : SpentOutAt G S m a c) (copy : Copy m heap b a 40) :
    SpentOutAt G S heap b c :=
  have eq (off w : Nat) (le : off + w ≤ 40) : readLE heap (b + BitVec.ofNat 64 off) w =
      readLE m (a + BitVec.ofNat 64 off) w := read_copied fun i lt => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy _ (by omega)
  { amount := (read_copied fun i lt => copy i (by omega)).trans one.amount
    script := by rw [eq 8 8 (by decide)]; exact one.script
    len := (eq 16 8 (by decide)).trans one.len
    room := by rw [eq 24 8 (by decide)]; exact one.room
    height := (eq 32 4 (by decide)).trans one.height
    low := one.low
    first := (eq 36 1 (by decide)).trans one.first }

end BtcLean.Impl.ISA.RV64.Go
