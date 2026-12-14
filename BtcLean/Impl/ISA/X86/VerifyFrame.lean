import BtcLean.Impl.ISA.X86.VerifyCalls

/-!
  # Memory across the two x86-64 interpreter calls

  The interpreter may write its child stack and two fields of the
  current execution data. The error field lies outside both frames.
  This leaves the verifier's saved words, inputs and stack vectors
  unchanged on an empty program.

  Checked claims:
  * The live verifier fields retain their values across both calls.
  * The combined frame and optional error field cover all writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp data err canary : Word} {size : Nat}

/-- A caller range outside the combined frame is also outside any
prefix of it. -/
theorem stackPrefix {a : Word} {n : Nat} (h : DisjointRead sp 2632 a n) (fits : size ≤ 2632) :
    DisjointRead sp size a n := fun i hi => le_trans fits (h i hi)

/-- Stores confined to a prefix of the combined frame preserve caller reads. -/
theorem Preserved.ofFrame (frame : Framed m heap sp size) (fits : size ≤ 2632) :
    Preserved sp err m heap := fun a n out => frame a n (stackPrefix out.1 fits)

private theorem above {lo : Nat} {off : Word} {n : Nat} (low : lo ≤ off.toNat)
    (high : off.toNat + n ≤ 2632) : DisjointRead sp lo (sp + off) n := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem keeps (frame : Framed m heap sp 2568)
    (off : Word) (low : 2568 ≤ off.toNat) (high : off.toNat + 8 ≤ 2632) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 :=
  frame _ _ (above low high)

/-- Writes below the saved canary leave it and all six saved registers intact. -/
theorem Saved.after (saved : Saved m sp canary r) (frame : Framed m heap sp 2568) :
    Saved heap sp canary r := by
  simp (disch := decide) only [Saved, keeps frame]
  exact saved

/-- The two interpreter invocations have distinct execution data objects. -/
def Object (data : Word) : Prop := data = 2176 ∨ data = 2304

private theorem apart {n : Nat} (safe : DisjointRead err 4 sp 2632) (off : Word)
    (high : off.toNat + n ≤ 2632) : DisjointRead err 4 (sp + off) n := by
  simpa using safe.field off.toNat n high

private theorem inChild {off : Word} {n : Nat} (safe : DisjointRead sp 2632 err n)
    (fits : off.toNat + size ≤ 2632) : DisjointRead (sp + off) size err n := by
  simpa using safe.storeField off.toNat size fits

private theorem inside (obj : Object data) (off : Word) (n : Nat)
    (low : 1848 ≤ off.toNat) (high : off.toNat + n ≤ 2632)
    (gap : off.toNat + n ≤ 2176 ∨ 2344 ≤ off.toNat) :
    DisjointRead (sp + data + 36) 4 (sp + off) n ∧
    DisjointRead (sp + data + 33) 1 (sp + off) n := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rcases obj with rfl | rfl
  all_goals
    constructor <;> apply DisjointRead.atOffsets <;> intro i <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (2176 : Word).toNat = 2176 by rfl, show (2304 : Word).toNat = 2304 by rfl,
        show (36 : Word).toNat = 36 by rfl, show (33 : Word).toNat = 33 by rfl] <;> omega

/-- An empty interpreter call leaves caller fields above its frame
and outside both execution data records untouched. -/
theorem emptySlot (status : Status p sp err) (obj : Object data)
    (frame : Framed (Eval.result err (sp + data) m) heap sp 1848) (off : Word) (n : Nat)
    (low : 1848 ≤ off.toNat) (high : off.toNat + n ≤ 2632)
    (gap : off.toNat + n ≤ 2176 ∨ 2344 ≤ off.toNat) :
    readLE heap (sp + off) n = readLE m (sp + off) n := by
  rw [frame _ _ (above low high)]
  obtain ⟨a, b⟩ := inside (sp := sp) obj off n low high gap
  exact Eval.result_read m ⟨a, b, fun h => apart (status h).2 off high⟩

/-- An empty interpreter call does not overwrite the witness pointer
stored between the script arguments and the flags. -/
theorem witnessAfter (status : Status p sp err) (obj : Object data)
    (frame : Framed (Eval.result err (sp + data) m) heap sp 1848) :
    readLE heap (sp + 1952#64) 8 = readLE m (sp + 1952#64) 8 :=
  emptySlot status obj frame _ _ (by decide) (by decide) (by decide)

/-- A disjoint caller word remains outside every possible interpreter output. -/
theorem outside_outputs {a : Word} {n : Nat} (away : Outside sp err a n)
    (obj : Object data) : Eval.Outside err (sp + data) a n := by
  rw [Eval.Outside, BitVec.add_assoc, BitVec.add_assoc]
  rcases obj with rfl | rfl <;>
    exact ⟨inChild away.1 (by decide), inChild away.1 (by decide), away.2⟩

/-- On an empty program the combined footprint covers all interpreter
writes and none of the verifier's live fields change. -/
theorem intact (status : Status p sp (r 9)) (obj : Object data)
    (frame : Framed (Eval.result (r 9) (sp + data) m) heap sp 1848)
    (saved : Saved m sp canary r) (inputs : Inputs m sp r) (headers : Stacks sp m) :
    Preserved sp (r 9) m heap ∧ Saved heap sp canary r ∧ Inputs heap sp r ∧
      Stacks sp heap := by
  constructor
  · intro a n away
    rw [frame _ _ (stackPrefix away.1 (by decide))]
    exact Eval.result_read m (outside_outputs away obj)
  · simp (disch := decide) only [Saved, Inputs, Stacks, emptySlot status obj frame]
    exact ⟨saved, inputs, headers⟩

/-- Each execution data object is above the child frame and within
the combined writable region. -/
theorem outputs (write : UserSpan p.writable sp 2632) (status : Status p sp err)
    (obj : Object data) : Eval.Outputs p sp err (sp + data) := by
  refine ⟨?_, ?_, fun h => ⟨(status h).1, ?_⟩⟩
  · rw [BitVec.add_assoc]
    rcases obj with rfl | rfl <;>
      exact ⟨Spend.xSlot write (by decide), (above (by decide) (by decide)).flip⟩
  · rw [BitVec.add_assoc]
    rcases obj with rfl | rfl <;>
      exact ⟨Spend.xSlot write (by decide), (above (by decide) (by decide)).flip⟩
  · exact (stackPrefix (status h).2.flip (by decide)).flip

/-- No interpreter output overlaps its own return word. -/
theorem outside_link (status : Status p sp err) (obj : Object data) :
    Eval.Outside err (sp + data) (sp + 1848#64) 8 := by
  obtain ⟨pos, init⟩ := inside (sp := sp) obj 1848#64 8 (by decide) (by decide) (by decide)
  exact ⟨pos, init, fun h => apart (status h).2 _ (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify
