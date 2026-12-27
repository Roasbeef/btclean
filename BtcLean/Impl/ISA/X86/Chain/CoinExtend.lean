import BtcLean.Impl.ISA.RV64.Chain.CoinExtend
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.CoinCache
import BtcLean.Impl.ISA.X86.Chain.Go.Inputs

/-!
  # The inputs of the coin functions of btcd in a run with more inputs on x86-64

  Checked claims:
  * `opcodes_more`: the records of the opcodes stay inputs.
  * `coinInputs_more`: so do the constants and the global variables.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Extends Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BlockRules
open BtcLean.Impl.ISA.X86.Chain

variable {G : Program} {S S' : Given}

/-- The records of the opcodes stay inputs. -/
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

/-- The constants of the functions for the coins stay inputs. -/
theorem coinInputs_more (e : Extends S S') (h : CoinInputs G S) : CoinInputs G S' where
  table := opcodes_more e h.table
  entry := e.constant h.entry
  spent := e.constant h.spent
  outPoint := e.constant h.outPoint
  gl := { h.gl with
    ruleError := e.constant h.gl.ruleError
    numbers := e.within h.gl.numbers
    limits := e.within h.gl.limits
    zeroHash := e.text h.gl.zeroHash }
  types := by obtain ⟨⟩ := h.types; constructor <;> apply e.constant <;> assumption
  types' := by obtain ⟨⟩ := h.types'; constructor <;> apply e.constant <;> assumption

end BtcLean.Impl.ISA.X86.Go
