import BtcLean.Impl.ISA.X86.Reserve
import BtcLean.Impl.ISA.X86.EvalReturn
import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.RV64.EvalLimit

/-!
  # Combined stack limit in the x86-64 interpreter

  The linked code divides two byte distances by 24 using arithmetic
  shifts and multiplication. Both targets use the same inverse of
  three, so the arithmetic proof applies unchanged.

  Checked claims:
  * The comparison branches on the combined number of elements.
  * The interpreter increments the opcode position and tests the
    final cursor and conditional depth after a successful push.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base fs sp arg a b : Word} {n k : Nat}

/-- The limit check leaves memory, FS and all nonscratch registers intact. -/
def Tested (fs : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.mem = m ∧ t.fsBase = fs ∧ ∀ j, j ∉ [0, 2, 3, 13, 15] → t.regs j = r j

/-- The linked branch takes the error path precisely when the combined
number of elements in the two stacks exceeds 1000. -/
theorem limit (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (stack : UserSpan p.readable arg 24)
    (ptr : readLE m (sp + 160#64) 8 = arg)
    (start : readLE m arg 8 = a)
    (finish : readLE m (arg + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (alt : readLE m (sp + 320#64) 8 = b)
    (last : readLE m (sp + 328#64) 8 = b + BitVec.ofNat 64 (24 * k))
    (mainFits : 24 * n < 2 ^ 63) (altFits : 24 * k < 2 ^ 63)
    (valid : (base + 8016).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 638, r, f, m, fs⟩ (fun t =>
      t.pc = (if 1000 < n + k then base + 8016 else base + 723) ∧ Tested fs r m t) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr, addZero]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
    Spend.xSlot access (by decide), Spend.xSlot stack (by decide),
    by simpa using stack.field 0 8 (by decide), ?_⟩
  simp only [start, finish, alt, last]
  have factor : 12297829382473034411#64 = 0xaaaaaaaaaaaaaaab := rfl
  simp only [factor, RV64.Eval.count a mainFits, RV64.Eval.count b altFits, ← BitVec.ofNat_add]
  rw [Barrier.above]
  simp only [decide_eq_true_eq, BitVec.toNat_ofNat, show (1000 : Word).toNat = 1000 by rfl,
    Nat.mod_eq_of_lt (show k + n < 2 ^ 64 by omega)]
  have next := (ex.2 723 (by decide +kernel)).1
  by_cases many : 1000 < n + k
  case' pos =>
    rw [ite_eq_left (by omega), ite_eq_left many]
    refine ⟨valid, _, .refl, rfl, rfl, rfl, ?_⟩
  case' neg =>
    rw [ite_eq_right (by omega), ite_eq_right many]
    refine ⟨next, _, .refl, rfl, rfl, rfl, ?_⟩
  all_goals
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j0, j2, j3, j13, j15⟩ := hj
    simp [put_apply, j0, j2, j3, j13, j15]

/-- At the end of each successful iteration the opcode position advances
by one modulo the width of the counter. -/
def increment (m : Memory) (sp : Word) :=
  storeLE 4 m (sp + 108#64) (readLE m (sp + 108#64) 4 + 1)

/-- Another byte starts the next iteration. Otherwise the interpreter
branches on the number of pending conditionals. -/
theorem advance (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (valid : (base + 8080).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 723, r, f, m, fs⟩ (fun t =>
      t.pc = (if (readLE m (sp + 184#64) 8).toNat < (readLE m (sp + 144#64) 8).toNat
        then base + 490 else if (readLE m (sp + 96#64) 4).truncate 32 = 0 then base + 8080
        else base + 764) ∧ t.mem = increment m sp ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 0 → t.regs j = r j) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have ok : UserSpan p.writable (sp + 108#64) 4 := Spend.xSlot write (by decide)
  refine ⟨⟨Spend.xSlot access (by decide), ok⟩, ?_⟩
  have cur := mapStore (v := readLE m (sp + 108#64) 4 + 1) mapped ex ok
  x86_block cur
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, decide_eq_true_eq]
  split
  case' isTrue =>
    refine ⟨(ex.2 490 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_⟩
    intro j hj
    simp [put_apply, hj]
  case' isFalse =>
    x86_block cur
    simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot access (by decide), ?_⟩
    simp (disch := decide) only [DisjointRead.read_field]
    have eq (x : Word) :
        ((x.truncate 32).zeroExtend 64 |>.truncate 32 |>.zeroExtend 64) = 0 ↔
          x.truncate 32 = 0 := by
      simp [← BitVec.toNat_inj]
      omega
    simp only [beq_iff_eq, eq]
    split
    case' isTrue =>
      refine ⟨valid, _, .refl, rfl, rfl, rfl, ?_⟩
    case' isFalse =>
      refine ⟨(ex.2 764 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_⟩
    all_goals
      intro j hj
      simp [put_apply, hj]

end BtcLean.Impl.ISA.X86.Eval
