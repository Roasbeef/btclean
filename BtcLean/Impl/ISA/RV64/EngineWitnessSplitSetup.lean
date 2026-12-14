import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceSetup
import BtcLean.Impl.ISA.RV64.EngineWitnessSplitMemory
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # RV64 parsing of both supplied scripts

  Both scripts reside above the parser spill region and
  below the linked images. The width lookup may inspect any of
  the 256 opcode records, independent of the chosen length.

  Checked claims:
  * The pinned parser can read the selected unlocking slice.
  * Every script offset selects a readable, aligned width field.
  * The parser inputs hold for any complete sequence of pushes
    within the script byte limit.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Split

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {tokens : List Script.Token}
  (ok : Segment.ordered 0 (parts i count sig pk) = true)

include ok in
/-- The parser guard, executable methods and all table bindings
come from the same memory used by the constructor. -/
theorem image : ParserImage permissions live (memory i count sig pk) old (regs i pk 27) := by
  have h := EngineWitness.unlocking.image
  exact ⟨reload ok 23 rfl h.parser, reload ok 28 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, tables ok⟩

/-- A complete script in the caller data region supplies the parser
input in any memory containing those bytes. -/
theorem parsed {m : Memory} {bytes : List UInt8} {data : Word}
    (lo : 0x9000 ≤ data.toNat) (hi : data.toNat ≤ 0xc000)
    (contents : ∀ j (hj : j < bytes.length),
      m (data + word j) = bytes[j].toBitVec)
    (seq : Parses bytes) (small : bytes.length ≤ 10000) :
    ParseInput permissions live m old 0x6000
      data (word bytes.length) bytes := by
  have h := EngineWitness.locking
  have a := h.access
  have bounded : data.toNat + bytes.length ≤ 0x4000000 := by omega
  have len : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lookup (op : UInt8) : Next.LookupAccess permissions data bytes.length op := by
    obtain ⟨guard, slot, _, table⟩ := Sequence.lookup small op
    exact ⟨guard, slot, readable (bounded.trans (by decide)), table⟩
  refine ⟨⟨a.layout, a.guard, a.guardFrame, a.guardSpill, ?_, ?_, a.separate, a.barrier,
    a.flag, a.flagSpill, fun _ _ => lookup _⟩, ?_, high ((by decide : old.toNat ≤ 0x9000).trans lo)
      bounded, contents, len.ge, by rw [len]; omega, seq⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
      a.tables.2⟩
  · exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
      a.spill.2⟩
  exact ⟨separate (by decide) (bounded.trans (by decide)) (.inl (le_trans (by decide) lo)),
    h.outside.2⟩

/-- The selected input points to a complete represented unlocking
script with the stated length and capacity. -/
theorem unlocking (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence sig tokens) (small : sig.length ≤ 10000) :
    ParseInput permissions live (memory i count sig pk) old (regs i pk 27)
      (entry ok valid fit).script (entry ok valid fit).cap sig :=
  parsed (data := 0xc000) (by decide) (by decide) (SplitFixture.unlocking ok) seq.parses small

include ok in
/-- The locking slice passed in registers points to its own complete
script, with the same parser tables and stack guard. -/
theorem locking (seq : PushSequence pk tokens) (small : pk.length ≤ 10000) :
    ParseInput permissions live (memory i count sig pk) old (regs i pk 27)
      (regs i pk 10) (regs i pk 12) pk :=
  parsed (data := 0x9000) (by decide) (by decide) (SplitFixture.locking ok) seq.parses small

end BtcLean.Impl.ISA.RV64.EngineWitness.Split
