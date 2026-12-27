import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BuilderTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.Model.Extend

/-!
  # The tables of btcd in a run with more inputs

  Checked claims:
  * `Extend.tables`, `Extend.globals`, `Extend.opcodes` and `Extend.logger`: the tables
    of methods, the global variables, the table of opcodes and the logger stay in memory.
  * `LogTypes.extend` and `BuilderTypes.extend`: so do these type descriptors.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {G : Program} {S S' : Given}

/-- The larger run extends the smaller one. -/
theorem Extend.extends (more : Extend S S') : Extends S S' :=
  ⟨fun x own => (more x own).1, fun x own => (more x own).2⟩

/-- A table stays in memory. -/
theorem Extend.table (more : Extend S S') {a : Word} {bytes : Array (BitVec 8)}
    (h : Table G S a bytes) : Table G S' a bytes :=
  ⟨Constant.extend h.constant more, h.shown⟩

/-- The tables of methods stay in memory. -/
theorem Extend.tables (more : Extend S S') (h : BtcdTables G S) : BtcdTables G S' where
  medianTime := more.table h.medianTime
  blockNode := more.table h.blockNode
  chain := more.table h.chain
  billionInverse := more.table h.billionInverse

/-- A global big integer stays in memory. -/
theorem Extend.bigGlobal (more : Extend S S') {p a d : Word} {len cap : Nat} {z : Int}
    (h : BigGlobal G S p a d len cap z) : BigGlobal G S' p a d len cap z where
  shown := h.shown
  own := more.extends.within h.own
  ptr := (more.extends.read h.own).trans h.ptr
  big := more.extends.big h.big

/-- The global variables stay in memory. -/
theorem Extend.globals (more : Extend S S') (h : BtcdGlobals G S) : BtcdGlobals G S' where
  zone_shown := h.zone_shown
  zone_own := more.extends.within h.zone_own
  zone := (more.extends.read h.zone_own).trans h.zone
  one := by
    obtain ⟨a, d, len, cap, one⟩ := h.one
    exact ⟨a, d, len, cap, more.bigGlobal one⟩
  most := by
    obtain ⟨a, d, len, cap, most⟩ := h.most
    exact ⟨a, d, len, cap, more.bigGlobal most⟩

/-- The table of opcodes stays in memory. -/
theorem Extend.opcodes (more : Extend S S') (h : OpcodeRecords G S) : OpcodeRecords G S' where
  slot_shown := h.slot_shown
  slot_own := more.extends.within h.slot_own
  slot := (more.extends.read h.slot_own).trans h.slot
  shown := h.shown
  own := more.extends.within h.own
  mapped := by
    intro i lt j low
    have size : TokenizerImages.btcdRV64Opcodes.size = 256 := by decide +kernel
    refine (more.extends.same _ (h.own _ ?_)).trans (h.mapped i lt j low)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hits_offset (by omega)
  error := Constant.extend h.error more

/-- The logger stays in memory. -/
theorem Extend.logger (more : Extend S S') {v t o f : Word} (h : Logger G S v t o f) :
    Logger G S' v t o f :=
  have own : Within S.I (v, 8) := fun x hit => h.own x ((show Part (v, 8) (v, 16) by region) x hit)
  have own₂ : Within S.I (v + 8#64, 8) :=
    fun x hit => h.own x ((show Part (v + 8#64, 8) (v, 16) by region) x hit)
  { shown := h.shown
    own := more.extends.within h.own
    table := (more.extends.read own).trans h.table
    object := (more.extends.read own₂).trans h.object
    shown' := h.shown'
    own' := more.extends.within h.own'
    method := (more.extends.read h.own').trans h.method
    even := h.even
    debugf := h.debugf }

/-- The types of the arguments of a log line stay in memory. -/
theorem LogTypes.extend (h : LogTypes S) (more : Extend S S') : LogTypes S' where
  one := Constant.extend h.one more
  two := Constant.extend h.two more
  three := Constant.extend h.three more

/-- So do the types of the script builder. -/
theorem BuilderTypes.extend (h : BuilderTypes S) (more : Extend S S') : BuilderTypes S' where
  config := Constant.extend h.config more
  builder := Constant.extend h.builder more

end BtcLean.Impl.ISA.RV64.Chain.Model
