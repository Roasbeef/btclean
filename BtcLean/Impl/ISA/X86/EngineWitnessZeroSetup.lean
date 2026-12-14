import BtcLean.Impl.ISA.X86.EngineWitnessZeroMemory

/-!
  # Checking the AMD64 OP_0 OP_NOP constructor fixture

  The code images remain at their original addresses. Reuse the
  permission proofs and read the linked bytes again in this memory.

  Checked claims:
  * The constructor and both allocator calls have their required
    images and permissions.
  * The parser reads the empty scriptSig and the two locking bytes
    with valid stack, guard and opcode record access.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live interval high low separate)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 16384

/-- A segment installed again at the same address retains the
original access permissions, liveness and separation. -/
theorem reload {a : Word} {bytes : Array (BitVec 8)} {access : Prop}
    (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (prior : Loaded live old EngineWitness.memory a bytes access) :
    Loaded live old memory a bytes access :=
  ⟨Segment.mapped ordered idx, prior.2⟩

/-- NewEngine's linked callees, type descriptors and barrier flag
are present in the two-byte fixture. -/
theorem setup : Setup permissions live old memory := by
  have h := EngineWitness.setup
  exact ⟨reload 26 rfl h.engine, reload 19 rfl h.allocator, reload 38 rfl h.engineType,
    reload 36 rfl h.pairType, h.flag, h.protectedFlag, h.separate, disabled, h.frame,
    h.read, h.write⟩

/-- The slice allocator and its element descriptor are available. -/
theorem stackSetup : StackSetup permissions live old memory := by
  have h := EngineWitness.stackSetup
  exact ⟨reload 20 rfl h.allocator, reload 34 rfl h.element⟩

variable {a : Word} {n : Nat}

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
  refine ⟨?_, reload 28 rfl EngineWitness.unlocking.parser,
    reload 33 rfl EngineWitness.unlocking.next,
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

/-- Both locking bytes select readable width-one opcode records. -/
theorem locking : Parsing permissions live memory old (regs 14) (regs 0) [0, 97] := by
  apply parsing (by decide)
  · intro i hi
    have bound : i < 2 := hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact script 0 (by decide)
    exact script 1 (by decide)
  · intro i hi
    have bound : i < 2 := hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
      exact ⟨readable (by decide), readable (by decide),
        readable (by decide), readable (by decide)⟩
  intro i hi
  have bound : i < 2 := hi
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide +kernel

end BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop
