import BtcLean.Impl.ISA.RV64.EngineWitnessMemory

/-!
  # Checking the RV64 constructor fixture

  Each listed symbol has the permissions required at its actual
  linked address. The selected nil scriptSig and the one-byte
  locking script share the parser image and initialized tables.

  Checked claims:
  * The fixture satisfies Setup, StackSetup and Transaction.
  * The linked parser can read both script headers and the OP_1
    byte, with sufficient room for the tokenizer calls.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 16384

variable {a : Word} {n : Nat} {bytes : Array (BitVec 8)}

/-- A range in the low input area is protected by the caller. -/
theorem low (fit : a.toNat + n ≤ 0x7000) : Span live a n := by
  apply interval (by omega)
  intro x _ hi
  exact ⟨by omega, .inl (by omega)⟩

/-- The original frame and the linked images are live above the
temporary parser and Execute stack frames. -/
theorem high (start : old.toNat ≤ a.toNat) (fit : a.toNat + n ≤ 0x4000000) :
    Span live a n :=
  interval (by omega) (fun _ lo hi => ⟨by omega, .inr (start.trans lo)⟩)

/-- Every specified text image in the executable range is mapped
with a halfword-aligned entry and lies above the stack. -/
theorem text (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (ok : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
    Loaded live old memory a bytes (TextAccess permissions a bytes.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) ok.2.1
  refine ⟨Segment.mapped ordered idx, ⟨ok.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨ok.2.1.trans lo, hi.trans_le ok.2.2⟩

/-- The type descriptor and interface images lie outside the frame
and stay readable and protected. -/
theorem descriptor (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (ok : old.toNat + 296 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4000000) :
    Loaded live old memory a bytes (Span permissions.readable a bytes.size) :=
  ⟨Segment.mapped ordered idx, readable (by omega), high (by omega) ok.2,
    separate (by decide) (by omega) (.inl ok.1)⟩

/-- The linked constructor, newobject trampoline and callee, both
descriptors, the barrier flag and all stack slots are available. -/
theorem setup : Setup permissions live old memory :=
  ⟨text 29 rfl (by decide +kernel), text 21 rfl (by decide +kernel),
    text 19 rfl (by decide +kernel), descriptor 41 rfl (by decide +kernel),
    descriptor 39 rfl (by decide +kernel), ⟨by decide, readable (by decide)⟩,
    high (by decide) (by decide), separate (by decide) (by decide) (by decide),
    disabled, ⟨high (by decide) (by decide), high (by decide) (by decide)⟩,
    readable (by decide), writable (by decide) (by decide), by decide⟩

/-- Both makeslice requests refer to linked code and the correct
slice descriptor. -/
theorem stackSetup : StackSetup permissions live old memory :=
  ⟨text 23 rfl (by decide +kernel), text 20 rfl (by decide +kernel),
    descriptor 37 rfl (by decide +kernel)⟩

/-- The full transaction prefix copied into the engine remains live. -/
theorem transaction : Transaction permissions live old (regs 13) :=
  ⟨readable (by decide), by decide, low (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The parser and tokenizer symbols are executable above the caller
stack. Their local frames have the required read and write access. -/
theorem layout : Parse.Layout permissions (child old) :=
  ⟨(text (a := btcdRV64CheckScriptParsesBase) (bytes := btcdRV64CheckScriptParses)
      31 rfl (by decide +kernel)).2.1,
    separate (by decide) (by decide +kernel) (by decide +kernel),
    readable (by decide), writable (by decide) (by decide), by decide,
    (text (a := btcdRV64NextBase) (bytes := btcdRV64Next) 36 rfl (by decide +kernel)).2.1,
    separate (by decide) (by decide +kernel) (by decide +kernel),
    ⟨by decide, writable (by decide) (by decide)⟩, ⟨by decide, readable (by decide)⟩⟩

private theorem away {data : Word} {len : Nat} (lo : 0x7000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x9000) (fit : data.toNat + len ≤ 0x7000) :
    OutsideTables a n data len btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
  refine ⟨separate (by omega) (by omega) (.inr (fit.trans lo)), ?_, ?_, ?_⟩
  all_goals exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

private theorem parsing {data : Word} {code : List UInt8}
    (fit : data.toNat + code.length ≤ 0x7000)
    (contents : ∀ i (hi : i < code.length), memory (data + word i) = code[i].toBitVec)
    (lookup : ∀ i (hi : i < code.length), Next.LookupAccess permissions data code.length code[i])
    (width : Parse.WidthOne code) :
    Parsing permissions live memory old (regs 27) data code := by
  refine ⟨?_, text 31 rfl (by decide +kernel), text 36 rfl (by decide +kernel),
    low (by decide), separate (by decide) (by decide) (by decide),
    by rw [guard]; decide, away (by decide) (by decide) fit, low fit,
    high (by decide) (by decide), high (by decide) (by decide),
    high (by decide) (by decide), contents, tables, width⟩
  exact ⟨layout, ⟨by decide, readable (by decide)⟩,
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    away (by decide) (by decide) fit, away (by decide) (by decide) fit,
    separate (by decide) (by decide +kernel) (by decide +kernel), setup.flag,
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide), lookup⟩

/-- The nil unlocking slice has no accessible script byte. -/
theorem unlocking : Parsing permissions live memory old (regs 27) entry.script [] := by
  apply parsing (by decide)
  all_goals intro i hi; simp at hi

/-- The OP_1 byte selects a readable width-one record. -/
theorem locking : Parsing permissions live memory old (regs 27) (regs 10) [81] := by
  apply parsing (by decide)
  all_goals
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst i
    simp only [List.getElem_cons_zero]
  · rw [word, BitVec.add_zero]
    exact script
  · exact ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
      readable (by decide), ⟨by decide, readable (by decide)⟩⟩
  · decide +kernel

end BtcLean.Impl.ISA.RV64.EngineWitness
