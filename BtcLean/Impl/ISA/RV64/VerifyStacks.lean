import BtcLean.Impl.ISA.RV64.VerifyPolicy

/-!
  # Initializing the two RV64 VerifyScript work stacks

  Each stack is a vector of three pointers. The first memset call
  initializes a field of the first interpreter's execution data.

  Checked claims:
  * The six vector pointers contain zero before the first call.
  * All seven stores lie below the saved canary.
  * The call targets the memset PLT stub and requests a 32-byte fill.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard : Word}

/-- Both work vectors have null begin, end and capacity pointers. -/
def Stacks (sp : Word) (m : Memory) : Prop :=
  readLE m (sp + 56) 8 = 0 ∧ readLE m (sp + 64) 8 = 0 ∧
  readLE m (sp + 72) 8 = 0 ∧ readLE m (sp + 80) 8 = 0 ∧
  readLE m (sp + 88) 8 = 0 ∧ readLE m (sp + 96) 8 = 0

/-- The zero fill has the right target, link, arguments and live caller state. -/
def Fill (base sp guard : Word) (r : Nat → Word) (link off : Word) (t : State) : Prop :=
  t.pc = (base + (-0x5ed0f2)) &&& ~~~1 ∧ t.regs 1 = base + link ∧
  t.regs 10 = sp + off ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
  Live r sp guard t.regs ∧ Stacks sp t.mem

/-- The relative jump target is the dynamically linked memset stub. -/
theorem fill_location (bias : Word) :
    bias + coreRV64VerifyScriptBase + (-0x5ed0f2) = bias + coreRV64MemsetPLTBase := by
  rw [BitVec.add_assoc]
  rfl

set_option maxHeartbeats 950000 in
-- Check each store and read back both complete vector headers.
/-- The outer verifier clears both vectors, sets the first initialization
byte and calls the linked stub with the first destination. -/
theorem firstFill (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 600 base part.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 134, regs, m⟩ (fun t =>
      Fill base sp guard r 168 217 t ∧ t.regs 18 = regs 18 ∧ Framed m t.mem sp 600) := by
  have stack := live.1
  have initial : Framed m m sp 600 := fun _ _ _ => rfl
  rv_block mapped
  iterate 7 rv_spill mapped safe stack write aligned
  rename_i last done
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, done⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simp (disch := decide) only [Stacks, DisjointRead.read_field, Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.Verify
