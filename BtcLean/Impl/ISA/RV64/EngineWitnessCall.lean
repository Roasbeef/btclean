import BtcLean.Impl.ISA.RV64.EngineStackInit
import BtcLean.Impl.ISA.Spend.WitnessFields
import BtcLean.Impl.ISA.WitnessImages

/-!
  # The RV64 constructor's witness call

  After installing both stacks the constructor reloads the input
  index, the pointer slice and the selected witness length. Both
  script headers come from the constructor spills.

  Checked claims:
  * With WITNESS and BIP16 set, the checked branch reaches
    buildWitnessProgram with both slices and the witness indicator.
  * A non-nil error returns a nil engine and the boxed error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r rs : Nat → Word}
  {sp vm : Word} {i count len n : Nat}

/-- The two flag checks and the selected input bound reach the
load of the original transaction's input array. -/
theorem witnessBounds (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DataAccess p.readable vm 4)
    (on : readLE heap vm 4 &&& 4096 ≠ 0) (p2sh : readLE heap vm 4 &&& 1 ≠ 0)
    (ptr : rs 5 = vm) (top : rs 2 = sp)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (fields : e.WitnessFields live n)
    (kept : Preserved live sp 296 m heap)
    (saved : Spills heap sp r e.script (word len) e.cap) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1206, rs, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1240 ∧ t.regs 2 = sp ∧ t.regs 27 = rs 27 ∧
      t.regs 5 = vm ∧ t.regs 6 = r 13 ∧ t.mem = heap) := by
  have size := (fields.after kept).1
  have tx : readLE heap (sp + 232) 8 = r 13 := saved.tx
  have idx : readLE heap (sp + 240) 8 = r 14 := saved.index
  rv_block mapped
  rw [ptr]
  refine ⟨flag, ?_⟩
  rw [ite_eq_right (by simpa using on)]
  rv_block mapped
  rw [ite_eq_right (by simpa using p2sh)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [tx]
  refine ⟨e.size.1, Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [size, idx]
  have valid : (r 14).toNat < (word count).toNat := by
    have h := e.fits
    have j := e.valid
    rw [e.index, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact j
  rw [ite_eq_right (by exact fun h => (not_le_of_gt valid) (of_decide_eq_true h))]
  exact ⟨_, .refl, rfl, top, rfl, ptr, rfl, rfl⟩

/-- With both flags set the checked constructor calls the helper with
the two selected slices and a bit indicating a nonempty witness. -/
theorem callWitness (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DataAccess p.readable vm 4)
    (on : readLE heap vm 4 &&& 4096 ≠ 0) (p2sh : readLE heap vm 4 &&& 1 ≠ 0)
    (ptr : rs 5 = vm) (top : rs 2 = sp)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (fields : e.WitnessFields live n)
    (kept : Preserved live sp 296 m heap)
    (saved : Spills heap sp r e.script (word len) e.cap) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1206, rs, heap⟩ (fun t =>
      t.pc = btcdRV64BuildWitnessProgramBase ∧ t.regs 1 = btcdRV64NewEngineBase + 1278 ∧
      t.regs 2 = sp ∧ t.regs 27 = rs 27 ∧ t.regs 10 = vm ∧
      t.regs 11 = e.script ∧ t.regs 12 = word len ∧ t.regs 13 = e.cap ∧
      t.regs 14 = r 10 ∧ t.regs 15 = r 11 ∧ t.regs 16 = r 12 ∧
      t.regs 17 = (if n = 0 then 0 else 1) ∧ t.mem = heap) := by
  obtain ⟨⟨pc, next, mem⟩, path, dest, stack, thread, engine, tx, same⟩ :=
    witnessBounds mapped ex flag on p2sh ptr top frame aligned e fields kept saved
  dsimp only at dest stack thread engine tx same
  subst pc mem
  have compose {a b : State} {post : State → Prop} (prefixPath : CheckedTrace p a b)
      (finish : CheckedArrives p b post) : CheckedArrives p a post := by
    obtain ⟨t, run, ok⟩ := finish
    exact ⟨t, prefixPath.trans run, ok⟩
  refine compose path ?_
  obtain ⟨_, data, slot, length⟩ := fields.after kept
  have off : readLE heap (sp + 112) 8 = r 14 <<< 3 := saved.offset
  rv_block mapped
  rw [stack, tx]
  refine ⟨e.data.1, Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [data, off]
  refine ⟨e.slot.1, ?_⟩
  rw [slot]
  refine ⟨fields.length.1, ?_⟩
  rw [length]
  iterate 6
    refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, stack, thread, engine, saved.ptr, saved.length,
    saved.capacity, saved.pk, saved.pkLength, saved.pkCap, ?_, rfl⟩
  change (if (0 : Word).toNat < (word n).toNat then (1 : Word) else 0) = _
  have fits := fields.fits
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : Word).toNat = 0 from rfl]
  split <;> split <;> first | rfl | omega

/-- A non-nil helper error returns the original boxed value and
interface table with a nil engine through the saved caller link. -/
theorem leaveWitness {ra : Word}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (error : r 10 ≠ 0) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 1278, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = r 10 ∧ t.regs 12 = r 11) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ite_eq_left (by simpa using error)]
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.NewEngine
