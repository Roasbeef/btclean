import BtcLean.Impl.ISA.RV64.EngineParse
import BtcLean.Impl.ISA.RV64.EnginePushBox

/-!
  # The error for a script of more than 10,000 bytes in RV64 NewEngine

  The loop over the two scripts compares each length with 10,000 before it calls the parser.
  For a longer script it builds an error in the frame and calls the conversion helper.

  Checked claims:
  * The call requests a copy of error 13 and its linked message descriptor.
  * The epilogue returns a nil engine and the converted error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp ra cursor script cap : Word}
  {i n : Nat}

/-- The registers and the frame at the call of the conversion helper for a script that is too
long. -/
def LongRequest (m : Memory) (sp g : Word) (t : State) : Prop :=
  t.pc = btcdRV64ConvTBase ∧ t.regs 1 = btcdRV64NewEngineBase + 984 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = errorType btcdRV64ErrorITab ∧
  t.regs 11 = sp + 136 ∧ Framed m t.mem sp 296 ∧ readLE t.mem sp 8 = readLE m sp 8 ∧
  Spend.ErrorAt t.mem (sp + 136) 13 0x5b29e3 49

/-- A script of more than 10,000 bytes at either loop index reaches the conversion helper. -/
theorem requestLongError (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 296) (top : sp.toNat % 8 = 0)
    (read : Span p.readable cursor 24) (aligned : cursor.toNat % 8 = 0)
    (slice : SliceAt m cursor script (word n) cap)
    (stack : r 2 = sp) (ptr : r 10 = cursor) (index : r 11 = word i)
    (range : i < 2) (long : 10000 < n) (bound : n < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 894, r, m⟩ (LongRequest m sp (r 27)) := by
  rv_block mapped
  rw [index, word_signed (by omega)]
  rw [ite_eq_right (by
    intro yes
    have h := of_decide_eq_true yes
    change (2 : Int) ≤ (i : Int) at h
    omega)]
  rv_block mapped
  simp only [ptr]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [slice.2.1, word_signed bound]
  rw [ite_eq_left (by
    refine decide_eq_true ?_
    change (10000 : Int) < (n : Int)
    omega)]
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    refine ⟨Spend.rvSlot write top (by decide) (by decide) (by decide), ?_⟩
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

/-- After the conversion the constructor returns a nil engine, the linked error table and the
allocated copy of the error. -/
theorem leaveLongError (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 984, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 10) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.NewEngine
