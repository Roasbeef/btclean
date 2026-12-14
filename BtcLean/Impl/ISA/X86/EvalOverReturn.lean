import BtcLean.Impl.ISA.X86.EvalSuccess
import BtcLean.Impl.ISA.X86.EvalNopCount

/-!
  # The x86-64 interpreter's operation count error

  The 202nd counted operation selects the error branch before
  dispatch. The interpreter loads the alternate stack pointers and
  writes the error only when the caller supplied a pointer.

  Checked claims:
  * The linked error path reports code six when requested.
  * The empty auxiliary vectors allow the normal epilogue to
    return false, restoring the caller.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}
  {holds : Memory → Prop} {s t : State}

/-- The optional status receives SCRIPT_ERR_OP_COUNT. -/
def countError (m : Memory) (err : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err 6

/-- The operation count error leaves a disjoint read unchanged. -/
theorem countError_read {a : Word} {j : Nat}
    (safe : err ≠ 0 → DisjointRead err 4 a j) :
    readLE (countError m err) a j = readLE m a j := by
  unfold countError
  split
  · rfl
  rename_i nz
  exact (safe nz).read_store _ _

private theorem ready (frame : ExitFrame p m base sp fs ret err r) :
    Retained p (countError m err) sp fs ret r := by
  apply frame.kept.after
  · intro off lo hi
    exact countError_read (fun nz => by simpa using (frame.out nz).2.field off.toNat 8 hi)
  · exact countError_read (fun nz => (frame.apart nz).1)
  · exact countError_read (fun nz => (frame.apart nz).2)

/-- With empty auxiliary vectors, the count error returns false,
preserving the caller and storing six at any supplied status pointer. -/
theorem returns_countError (frame : ExitFrame p m base sp fs ret err r)
    (bp : regs 5 = sp + 1840) :
    Returns p ⟨base + 1025, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 0 ∧
      t.mem = countError m err) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have middle : CheckedArrives p ⟨base + 1025, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 1344 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = countError m err) := by
    x86_block code
    simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot frame.access (by decide), Spend.xSlot frame.access (by decide),
      Spend.xSlot frame.access (by decide), ?_⟩
    rw [frame.slot, frame.alt, frame.last]
    by_cases nz : err = 0
    · subst err
      rw [ite_eq_left (by decide)]
      exact ⟨(ex.2 1344 (by decide +kernel)).1, _, .refl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by simpa using nz)]
    x86_block code
    simp only [zeroAdd, VectorFrame.addZero]
    refine ⟨(frame.out nz).1, ?_⟩
    have current := mapStore (v := 6) code ex (frame.out nz).1
    x86_block current
    refine ⟨(ex.2 1344 (by decide +kernel)).1, _, .refl, rfl, rfl,
      bp, rfl, rfl, rfl, ?_⟩
    simp only [countError, nz, ↓reduceIte]
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, dest, tls, fp, cur, last, no, same⟩ := middle
  dsimp only at dest tls fp cur last no same
  subst pc seg heap
  have vec : readLE (countError m err) (sp + 288#64) 8 = 0 :=
    (countError_read (fun nz => (frame.out nz).2.field 288 8 (by decide))).trans frame.empty
  exact Returns.prepend path (retireWith false (preserve path code ex) frame.access frame.stack
    (ready frame) fp cur last no vec ex)

end BtcLean.Impl.ISA.X86.Eval
