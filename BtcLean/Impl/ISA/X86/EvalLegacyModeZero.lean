import BtcLean.Impl.ISA.X86.EvalLegacyInputSkip
import BtcLean.Impl.ISA.X86.EvalLegacyModeSetup

/-!
  # Writing the zero sequence

  The clear branch uses the temporary at +148 and a distinct return
  offset from the original sequence load.

  Checked claims:
  * The caller writes four zero bytes and passes that exact slot to SHA.
  * The earlier nonvolatile registers and input index reach the call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The clearing branch stores the four-byte zero, then pushes its link. -/
def zeroSequenceFrame (m : Memory) (sp base : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 148) 0) (sp - 8) (base + 830)

/-- The measured SHA entry receives the receiver and the zeroed
four-byte slot. The effective input index does not change before the call. -/
theorem zeroSequenceCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (save : UserSpan p.writable (sp + 148) 4)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 798, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = zeroSequenceFrame m sp base ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 6 = sp + 148 ∧ t.regs 2 = 4) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨save, ?_⟩
  have stored := Eval.mapStore (v := 0) code ex save
  x86_block stored
  simp only [top]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
