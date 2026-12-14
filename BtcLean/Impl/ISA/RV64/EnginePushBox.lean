import BtcLean.Impl.ISA.RV64.EngineFields
import BtcLean.Impl.ISA.RV64.EngineResult

/-!
  # Boxing the non-push error in RV64 NewEngine

  A false IsPushOnlyScript result takes the early return branch.
  The linked stores build the three-word error in the local frame
  before calling the conversion helper through its trampoline.

  Checked claims:
  * The call requests a copy of error 48 and its linked message descriptor.
  * The epilogue returns a nil engine and the converted error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp ra : Word}

/-- A false scanner return reaches the linked conversion helper with
the non-push error descriptor and original caller link intact. -/
theorem requestPushError (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 582, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ t.regs 1 = btcdRV64NewEngineBase + 644 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = errorType btcdRV64ErrorITab ∧
      t.regs 11 = sp + 136 ∧ Framed m t.mem sp 296 ∧ readLE t.mem sp 8 = readLE m sp 8 ∧
      Spend.ErrorAt t.mem (sp + 136) 48 0x5a5912 35) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
  rename_i final done
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, stack, rfl, rfl, ?_, done, ?_⟩
  · simp [put_apply, stack]
  dsimp only
  constructor
  · have saved (a : Memory) : readLE a sp 8 = readLE a (sp + 0) 8 := by simp
    rw [saved, saved m]
    simp (disch := decide) only [DisjointRead.read_field]
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  decide

/-- After boxing, the constructor retires its return with a nil engine,
the linked error table and the allocated copy of the error. -/
theorem leavePushError (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 644, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 10) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.NewEngine
