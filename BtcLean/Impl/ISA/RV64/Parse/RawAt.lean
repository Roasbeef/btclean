import BtcLean.Impl.ISA.RV64.Parse.TxDraft

/-!
  # A transaction before its hashes in Core on RV64

  A `CMutableTransaction` has the two vectors, the version and the lock time. The
  constructor of a `CTransaction` moves them and adds the two hashes.

  Checked claims:
  * `Tighter.raw`: the object needs no writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The first 56 bytes of a transaction object. -/
structure RawAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 8 (a, 56)
  /-- The inputs. -/
  inputs : VectorAt p (InputAt p) 104 a tx.body.inputs.val m
  /-- The witness stacks inside the input records. -/
  witness : Rows p (StackAt p) 104 (readLE m a 8 + 80#64) (witnessStacks tx) m
  /-- The outputs. -/
  outputs : VectorAt p (OutputAt p) 40 (a + 24#64) tx.body.outputs.val m
  /-- The version. -/
  version : readLE m (a + 48#64) 4 = tx.body.version.toBitVec.setWidth 64
  /-- The lock time. -/
  lockTime : readLE m (a + 52#64) 4 = tx.body.lockTime.toBitVec.setWidth 64

variable {p q : Permissions} {a : Word} {tx : Tx} {m : Memory}

/-- Fewer writable bytes do no harm. -/
theorem Tighter.raw (t : Tighter p q) (h : RawAt p a tx m) : RawAt q a tx m :=
  { h with
    object := t.given h.object
    inputs := t.vector (fun _ _ => t.input) h.inputs
    witness := Tighter.rows (p := p) (fun _ _ => t.stack) h.witness
    outputs := t.vector (fun _ _ => t.output) h.outputs }

/-- The object of 56 bytes. The capacities of the vectors do not matter. -/
def rawLayout : RowLayout Tx where
  holds := RawAt
  step := 56
  live i := i < 16 ∨ 24 ≤ i ∧ i < 40 ∨ 48 ≤ i
  mono := Tighter.raw

/-- The object with the hashes, of 128 bytes. -/
def txLayout : RowLayout Tx where
  holds := TxAt
  step := 128
  live i := i < 16 ∨ 24 ≤ i ∧ i < 40 ∨ 48 ≤ i ∧ i < 121
  mono := Tighter.tx

end BtcLean.Impl.ISA.RV64.Parse
