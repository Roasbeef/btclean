import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteVerifierPublish
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTest

/-!
  # The verifier tag write and constructor returns on RV64

  Checked claims:
  * The success branch tags the cleared object before the payload copy.
  * Both exits follow the saved link back to opcodeCheckSig.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {w : Bool} {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- A successful constructor stores tag one at the start of the
cleared result and computes the address of its payload. -/
theorem verifierTag
    (mapped : Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (safe : DisjointRead sp 584 (makerBase w) (maker w).size)
    (write : Span p.writable sp 584) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (src : r 6 = sp + 64) :
    CheckedArrives p ⟨makerBase w + 426, r, m⟩ (fun t =>
      t.pc = makerBase w + 436 ∧
      t.mem = storeLE 1 m (sp + 296) (makerTag w) ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 6 = sp + 64 ∧ t.regs 7 = sp + 304) := by
  have start (mark : Word) := mapped.afterStore 1 mark (safe.storeField 296 1 (by decide))
  cases w <;> dsimp only [makerBase, maker, makerTag] at *
  · rv_block mapped
    rw [top]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have mapped := start 1
    rv_block mapped 436
    simp only [top]
    exact ⟨_, .refl, rfl, rfl, top, rfl, src, rfl⟩
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have mapped := start 2
  rv_block mapped 436
  simp only [top]
  exact ⟨_, .refl, rfl, rfl, top, rfl, src, rfl⟩

/-- The opcode resumes at its actual link with its original stack and
thread pointers and the two words returned by the constructor. -/
def ConstructorBack (w : Bool) (m : Memory) (sp g tag obj : Word) (s : State) : Prop :=
  s.pc = makerBack w ∧ s.mem = m ∧
  s.regs 2 = sp + 288 ∧ s.regs 27 = g ∧ s.regs 10 = tag ∧ s.regs 11 = obj

/-- The two checked exits reload the saved opcode link and return
the original parse error or a nil interface. -/
theorem verifierExit
    (mapped : Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (read : DataAccess p.readable sp 8)
    (saved : readLE m sp 8 = makerBack w)
    (top : r 2 = sp) (ok : Bool) :
    RunToRet (some p)
      ⟨makerBase w + (if ok then 548 else 350), r, m⟩
      (ConstructorBack w m sp (r 27) (if ok then 0 else r 22) (if ok then 0 else r 23)) := by
  unfold ConstructorBack
  have even : makerBack w &&& ~~~1 = makerBack w := by cases w <;> decide
  cases w <;> cases ok <;>
    simp only [makerBase, maker, Bool.false_eq_true, ↓reduceIte] at mapped ex ⊢
  all_goals
    have access : Need (some p) (fun p => TextAccess p _ _) := Need.some.mpr ex
    rv_block mapped
    rw [top, saved]
    exact ⟨read, even, trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
