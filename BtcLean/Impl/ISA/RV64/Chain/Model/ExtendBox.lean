import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables

/-!
  # A btcutil.Block with more inputs

  Checked claims:
  * `Extends.box`: a structure btcutil.Tx stays the same with more inputs.
  * `box_copy`: a copy of a structure btcutil.Block has the same block.
  * `BlockContextLibs.extend`: more inputs keep the constants for checkBlockContext.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {G : Program} {S S' : Given} {a : Word} {tx : Tx}

/-- A structure btcutil.Tx stays the same with more inputs. -/
theorem Extends.box (e : Extends S S') (h : BoxAt G S a tx) : BoxAt G S' a tx where
  shown := h.shown
  cells := h.cells
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.read h.own]
    exact e.tx h.msg
  raw := by
    rw [e.read (h.own'.part (by region)), e.read (h.own'.part (by region))]
    exact h.raw.imp_right fun ⟨cap, one⟩ => ⟨cap, e.raw (h.own'.part (by region)) one⟩

/-- A copy of a structure btcutil.Block has the same block. -/
theorem box_copy {x y : Word} {B : BtcLean.Block} (h : BlockBoxAt G S x B) (e : Extends S S')
    (shown : Shown G.p.readable 8 (y, 104)) (own : Within S'.I (y, 8))
    (own' : Within S'.I (y + 72#64, 25)) (msg : S'.data y = S.data x)
    (txs : S'.data (y + 72#64) = S.data (x + 72#64))
    (count : Slice S' (y + 72#64) B.txs.val.length)
    (complete : readLE S'.start (y + 96#64) 1 = 1#64) : BlockBoxAt G S' y B where
  shown := shown
  own := own
  own' := own'
  msg := msg ▸ e.block h.msg
  count := count
  txs := txs ▸ e.pointers (fun _ _ => Extends.box e) h.txs
  complete := complete

/-- The constants for the witness commitment stay in memory. -/
theorem WitnessLibs.extend (h : WitnessLibs G S) (more : Extend S S') : WitnessLibs G S' :=
  { h with
    gl := Globals.extend h.gl more
    magic := WitnessMagic.extend h.magic more
    types := BtcdTypes.extend h.types more
    types' := MerkleTypes.extend h.types' more
    type := Constant.extend h.type more }

/-- The constants for checkBlockContext stay in memory. -/
theorem BlockContextLibs.extend (h : BlockContextLibs G S) (more : Extend S S') :
    BlockContextLibs G S' :=
  { h with
    witness := WitnessLibs.extend h.witness more
    builder := BuilderTypes.extend h.builder more
    logs := LogTypes.extend h.logs more
    tables := more.tables h.tables
    globals := more.globals h.globals
    weight := Constant.extend h.weight more }

end BtcLean.Impl.ISA.RV64.Chain.Model
