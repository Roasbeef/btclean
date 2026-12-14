import BtcLean.Impl.ISA.X86.EngineWitnessMemory
import BtcLean.Impl.ISA.RV64.EngineWitnessSetup

/-!
  # AMD64 constructor and parser permissions

  The linked text lies above the replay inputs and stack. The same
  initial stack ranges as the RV64 witness hold the constructor frame.
  The parser and nested BP spill use AMD64 offsets.

  Checked claims:
  * The constructor, its two runtime callees and all descriptors
    have the required canonical user access.
  * The parser can read the empty unlocking slice and the one OP_1
    locking byte. The opcode record and guard are in place.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live interval high low separate)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 16384

variable {a : Word} {n : Nat} {bytes : Array (BitVec 8)}

/-- Each specified linked text image is mapped and executable at
canonical addresses above the stack. -/
theorem text (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (ok : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000) :
    Loaded live old memory a bytes (UserSpan permissions.executable a bytes.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) ok.1
  refine ⟨Segment.mapped ordered idx, interval (by omega) ?_,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨by omega, ok.1.trans lo, hi.trans_le ok.2⟩

/-- The type, jump table and interface images are readable,
outside the stack and protected through allocation. -/
theorem descriptor (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (ok : old.toNat + 296 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4000000) :
    Loaded live old memory a bytes (UserSpan permissions.readable a bytes.size) :=
  ⟨Segment.mapped ordered idx, readable (by omega), high (by omega) ok.2,
    separate (by decide) (by omega) (.inl ok.1)⟩

/-- The constructor, newobject, both descriptors and the live
barrier flag have the required mappings and permissions. -/
theorem setup : Setup permissions live old memory :=
  ⟨text 26 rfl (by decide +kernel), text 19 rfl (by decide +kernel),
    descriptor 38 rfl (by decide +kernel), descriptor 36 rfl (by decide +kernel),
    readable (by decide), high (by decide) (by decide),
    separate (by decide) (by decide) (by decide), disabled, high (by decide) (by decide),
    readable (by decide), writable (by decide) (by decide)⟩

/-- The makeslice entry and its slice descriptor are available. -/
theorem stackSetup : StackSetup permissions live old memory :=
  ⟨text 20 rfl (by decide +kernel), descriptor 34 rfl (by decide +kernel)⟩

/-- The initial transaction can be copied into the engine. -/
theorem transaction : Transaction permissions live old (regs 7) :=
  ⟨readable (by decide), low (by decide), separate (by decide) (by decide) (by decide)⟩

/-- The parser and nested tokenizer frame have user permissions. -/
theorem layout : Parse.Layout permissions (child old) :=
  ⟨(text (a := btcdAMD64CheckScriptParsesBase) (bytes := btcdAMD64CheckScriptParses)
      28 rfl (by decide +kernel)).2.1,
    separate (by decide) (by decide +kernel) (by decide +kernel),
    readable (by decide), writable (by decide) (by decide),
    (text (a := btcdAMD64NextBase) (bytes := btcdAMD64Next) 33 rfl (by decide +kernel)).2.1,
    separate (by decide) (by decide +kernel) (by decide +kernel),
    writable (by decide) (by decide), readable (by decide)⟩

private theorem away {data : Word} {len : Nat} (lo : 0x7000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x9000) (fit : data.toNat + len ≤ 0x7000) :
    OutsideTables a n data len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨separate (by omega) (by omega) (.inr (fit.trans lo)), ?_, ?_, ?_⟩
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

private theorem parsing {data : Word} {code : List UInt8}
    (fit : data.toNat + code.length ≤ 0x7000)
    (contents : ∀ i (hi : i < code.length), memory (data + word i) = code[i].toBitVec)
    (lookup : ∀ i (hi : i < code.length), Next.LookupAccess permissions data code.length code[i])
    (width : RV64.Parse.WidthOne code) :
    Parsing permissions live memory old (regs 14) data code := by
  refine ⟨?_, text 28 rfl (by decide +kernel), text 33 rfl (by decide +kernel),
    low (by decide), separate (by decide) (by decide) (by decide),
    by rw [guard]; decide, away (by decide) (by decide) fit, low fit,
    high (by decide) (by decide), high (by decide) (by decide),
    high (by decide) (by decide), contents, tables, width⟩
  exact ⟨layout, readable (by decide),
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    away (by decide) (by decide) fit, away (by decide) (by decide) fit,
    separate (by decide) (by decide +kernel) (by decide +kernel), setup.flag,
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide), lookup⟩

/-- The nil unlocking slice has no accessible script byte. -/
theorem unlocking : Parsing permissions live memory old (regs 14) entry.script [] := by
  apply parsing (by decide)
  all_goals intro i hi; simp at hi

/-- The OP_1 byte selects a readable width-one record. -/
theorem locking : Parsing permissions live memory old (regs 14) (regs 0) [81] := by
  apply parsing (by decide)
  all_goals
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst i
    simp only [List.getElem_cons_zero]
  · rw [word, BitVec.add_zero]
    exact script
  · exact ⟨readable (by decide), readable (by decide),
      readable (by decide), readable (by decide)⟩
  · decide +kernel

end BtcLean.Impl.ISA.X86.EngineWitness
