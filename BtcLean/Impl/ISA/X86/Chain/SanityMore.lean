import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.X86.Chain.SanityLibs

/-!
  # The libraries of btcd's checkBlockSanity with more inputs on x86-64

  Checked claims:
  * `SanityLibs.more`: the constants of the program are still inputs when a part of the run
    has more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Extends)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S S' : Given} {V : SetView} {p : Word} {times : Nat → Prop}

/-- The opcode table with more inputs. -/
theorem OpcodeRecords.more (h : OpcodeRecords G S) (e : Extends S S') : OpcodeRecords G S' where
  slot_shown := h.slot_shown
  slot_own := e.within h.slot_own
  slot := (e.read h.slot_own).trans h.slot
  shown := h.shown
  own := e.within h.own
  mapped i lt j small := by
    have size : TokenizerImages.btcdAMD64Opcodes.size = 256 := by decide +kernel
    refine (e.same _ (h.own _ ?_)).trans (h.mapped i lt j small)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hits_offset (by omega)
  error := e.constant h.error

/-- All of this holds with more inputs, too. -/
theorem SanityLibs.more (h : SanityLibs G S V p times) (e : Extends S S') :
    SanityLibs G S' V p times :=
  { h with
    gl := {
      ruleError := e.constant h.gl.ruleError
      numbers := e.within h.gl.numbers
      numbersShown := h.gl.numbersShown
      limits := e.within h.gl.limits
      limitsShown := h.gl.limitsShown
      zeroHash := e.text h.gl.zeroHash }
    types := ⟨e.constant h.types.bigInt, e.constant h.types.word, e.constant h.types.limb,
      e.constant h.types.ruleError, e.constant h.types.hash, e.constant h.types.time,
      e.constant h.types.int64, e.constant h.types.blockNode⟩
    types' := ⟨e.constant h.types'.branches, e.constant h.types'.byte, e.constant h.types'.bool,
      e.constant h.types'.txPointer, e.constant h.types'.txBox⟩
    tables := ⟨e.table h.tables.medianTime, e.table h.tables.blockNode, e.table h.tables.chain⟩
    globals := {
      zone_shown := h.globals.zone_shown
      zone_own := e.within h.globals.zone_own
      zone := (e.read h.globals.zone_own).trans h.globals.zone
      one := by
        obtain ⟨a, d, len, cap, big⟩ := h.globals.one
        exact ⟨a, d, len, cap, e.global big⟩
      most := by
        obtain ⟨a, d, len, cap, big⟩ := h.globals.most
        exact ⟨a, d, len, cap, e.global big⟩ }
    opcodes := OpcodeRecords.more h.opcodes e }

end BtcLean.Impl.ISA.X86.Chain
