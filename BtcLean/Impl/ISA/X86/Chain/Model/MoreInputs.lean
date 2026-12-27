import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.BuilderTypes
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.X86.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.X86.Chain.LogTypes
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes

/-!
  # The constants of btcd in a run with more inputs on x86-64

  Checked claims:
  * `types_more`, `merkleTypes_more`, `builderTypes_more`, `logTypes_more`: the type
    descriptors stay in memory.
  * `tables_more`, `globals_more`, `blockGlobals_more`, `opcodes_more` and `magic_more`: so
    do the tables and the global variables.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.ISA.RV64.Go (Extends Given)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {G : Program} {S S' : Given}

/-- The type descriptors stay in memory. -/
theorem types_more (e : Extends S S') (h : BtcdTypes S) : BtcdTypes S' :=
  ⟨e.constant h.bigInt, e.constant h.word, e.constant h.limb, e.constant h.ruleError,
    e.constant h.hash, e.constant h.time, e.constant h.int64, e.constant h.blockNode⟩

/-- So do those of the merkle root. -/
theorem merkleTypes_more (e : Extends S S') (h : MerkleTypes S) : MerkleTypes S' :=
  ⟨e.constant h.branches, e.constant h.byte, e.constant h.bool, e.constant h.txPointer,
    e.constant h.txBox⟩

/-- So do those of the script builder. -/
theorem builderTypes_more (e : Extends S S') (h : BuilderTypes S) : BuilderTypes S' :=
  ⟨e.constant h.config, e.constant h.builder⟩

/-- So do those of the arguments of a log line. -/
theorem logTypes_more (e : Extends S S') (h : LogTypes S) : LogTypes S' :=
  ⟨e.constant h.one, e.constant h.two, e.constant h.three⟩

/-- The tables of methods stay in memory. -/
theorem tables_more (e : Extends S S') (h : BtcdTables G S) : BtcdTables G S' :=
  ⟨e.table h.medianTime, e.table h.blockNode, e.table h.chain⟩

/-- The global variables for headers stay in memory. -/
theorem globals_more (e : Extends S S') (h : BtcdGlobals G S) : BtcdGlobals G S' where
  zone_shown := h.zone_shown
  zone_own := e.within h.zone_own
  zone := (e.read h.zone_own).trans h.zone
  one := by
    obtain ⟨a, d, len, cap, big⟩ := h.one
    exact ⟨a, d, len, cap, e.global big⟩
  most := by
    obtain ⟨a, d, len, cap, big⟩ := h.most
    exact ⟨a, d, len, cap, e.global big⟩

/-- The constants of the block checks stay in memory. -/
theorem blockGlobals_more (e : Extends S S') (h : Globals G S) : Globals G S' where
  ruleError := e.constant h.ruleError
  numbers := e.within h.numbers
  numbersShown := h.numbersShown
  limits := e.within h.limits
  limitsShown := h.limitsShown
  zeroHash := e.text h.zeroHash

/-- The table of opcodes stays in memory. -/
theorem opcodes_more (e : Extends S S') (h : OpcodeRecords G S) : OpcodeRecords G S' where
  slot_shown := h.slot_shown
  slot_own := e.within h.slot_own
  slot := (e.read h.slot_own).trans h.slot
  shown := h.shown
  own := e.within h.own
  mapped := by
    intro i lt j low
    have size : TokenizerImages.btcdAMD64Opcodes.size = 256 := by decide +kernel
    refine (e.same _ (h.own _ ?_)).trans (h.mapped i lt j low)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hits_offset (by omega)
  error := e.constant h.error

/-- So does the header of a witness commitment. -/
theorem magic_more (e : Extends S S') (h : WitnessMagic G S) : WitnessMagic G S' where
  shown := h.shown
  own := e.within h.own
  data := (e.read (h.own.part (by region))).trans h.data
  size := (e.read (h.own.part (by region))).trans h.size
  text := e.text h.text

end BtcLean.Impl.ISA.X86.Chain.Model
