import BtcLean.Impl.ISA.RV64.EngineParseInput
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceMemory
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # Read access for a variable RV64 locking script

  The locking script resides above the parser spill region and
  below the linked images. The width lookup may inspect any of
  the 256 opcode records, independent of the chosen length.

  Checked claims:
  * The pinned parser can read the selected nil unlocking slice.
  * Every script offset selects a readable, aligned width field.
  * The parser inputs hold for any complete sequence of pushes
    within the script byte limit.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}
  (ok : Segment.ordered 0 (parts i count bytes) = true)

include ok in
/-- The parser guard, executable methods and all table bindings
come from the same memory used by the constructor. -/
theorem image : ParserImage permissions live (memory i count bytes) old (regs i bytes 27) := by
  have h := EngineWitness.unlocking.image
  exact ⟨reload ok 22 rfl h.parser, reload ok 27 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, tables ok⟩

/-- Every possible opcode selects an aligned and readable width field. -/
theorem lookup {n : Nat} (size : n ≤ 10000) (op : UInt8) :
    Next.LookupAccess permissions 0x9000 n op := by
  have fit : (0x9000 : Word).toNat + n ≤ 0x4070000 :=
    (Nat.add_le_add_left size _).trans (by decide)
  refine ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
    readable fit, ?_⟩
  have bound := op.toBitVec.isLt
  have address : (record btcdRV64OpcodesBase op + 24).toNat =
      0xa74aa0 + op.toBitVec.toNat * 32 + 24 := by
    rw [record, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth_of_le (by decide), show (32 : Word).toNat = 32 from rfl,
      show (24 : Word).toNat = 24 from rfl,
      show btcdRV64OpcodesBase.toNat = 0xa74aa0 from rfl]
    omega
  exact ⟨by rw [address]; omega, readable (by rw [address]; omega)⟩

/-- The selected input has an empty unlocking slice. -/
theorem unlocking (valid : i < count) (fit : count ≤ 2 ^ 21) :
    ParseInput permissions live (memory i count bytes) old (regs i bytes 27)
      (entry ok valid fit).script (entry ok valid fit).cap [] :=
  ⟨EngineWitness.unlocking.access, EngineWitness.unlocking.outside,
    EngineWitness.unlocking.backing, by simp, Nat.zero_le _,
    show (0 : Word).toNat < 2 ^ 63 by decide, parses_nil⟩

include ok in
/-- All locking bytes and table accesses satisfy the linked parser's
preconditions for this push sequence. -/
theorem locking (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000) :
    ParseInput permissions live (memory i count bytes) old (regs i bytes 27) (regs i bytes 10)
      (regs i bytes 12) bytes := by
  have h := EngineWitness.locking
  have a := h.access
  have bounded : (0x9000 : Word).toNat + bytes.length ≤ 0x4000000 :=
    (Nat.add_le_add_left small _).trans (by decide)
  have len : (regs i bytes 12).toNat = bytes.length := by
    change (word bytes.length).toNat = _
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change ParseInput permissions live (memory i count bytes) old (regs i bytes 27) 0x9000
    (regs i bytes 12) bytes
  refine ⟨⟨a.layout, a.guard, a.guardFrame, a.guardSpill, ?_, ?_, a.separate, a.barrier,
    a.flag, a.flagSpill, fun _ _ => lookup small _⟩, ?_, high (by decide) bounded,
    script ok, len.ge, by rw [len]; omega, seq.parses⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (by decide)), a.tables.2⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (by decide)), a.spill.2⟩
  exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (by decide)), h.outside.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Sequence
