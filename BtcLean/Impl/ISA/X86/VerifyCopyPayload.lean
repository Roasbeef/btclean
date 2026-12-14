import BtcLean.Impl.ISA.X86.VerifyCopyRequest
import BtcLean.Impl.ISA.X86.StackCopyData

/-!
  # The x86-64 P2SH copy's first payload allocation

  The linked verifier reads the first source header, clears the three
  destination pointers and selects the nonempty payload path.

  Checked claims:
  * For payloads of 1 through 520 bytes, the linked operator new
    receives the actual byte count, with the original copy cursors
    in the callee-saved registers and a readable pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst : Word} {n : Nat}

/-- The allocator sees three zero pointers after the linked stores,
even after the verifier pushes the second link. -/
theorem copyCleared (separate : DisjointRead (sp + 1864#64) 8 dst 24) :
    Core.Output.Header (storeLE 8 (StackCopy.cleared m dst) (sp + 1864#64) (base + 1342))
      dst 0 0 0 := by
  apply VectorFrame.header (fun _ _ away => away.read_store _ _) separate
  unfold StackCopy.cleared Core.Output.Header
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv_lhs => arg 2; rw [← BitVec.add_zero dst]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight ..

/-- At the nonempty copy continuation the verifier clears the first
destination header and requests exactly the source payload length.
The only other write is the new call's return link. -/
theorem requestCopyPayload (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1872) (bp : r 5 = sp + 2624)
    (more : readLE m (sp + 1904#64) 8 ≠ r 3)
    (read : UserSpan p.readable (r 3) 24) (out : UserSpan p.writable (r 0) 24)
    (pos : 0 < n) (limit : n ≤ 520)
    (first : readLE m (r 3) 8 = buf)
    (last : readLE m (r 3 + 8) 8 = buf + word n)
    (target : (base + 0x2cf370).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1302, r, f, m, fs⟩ (fun t =>
      t.pc = base + 0x2cf370 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1864 ∧
      t.regs 5 = sp + 2624 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 0 ∧ t.regs 14 = r 0 ∧ t.regs 12 = word n ∧ t.regs 7 = word n ∧
      readLE t.mem (t.regs 4) 8 = base + 1342 ∧ UserSpan p.readable (t.regs 4) 8 ∧
      t.mem = storeLE 8 (StackCopy.cleared m (r 0)) (sp + 1864#64) (base + 1342)) := by
  have distance : buf + word n - buf = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ne : buf + word n ≠ buf := by
    intro eq
    rw [eq, BitVec.sub_self] at distance
    rw [← distance, BitVec.toNat_zero] at size
    omega
  have nonneg : ¬(word n).toInt < 0 := by
    simp only [BitVec.toInt_eq_toNat_cond, size]
    omega
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  have dst : UserSpan p.writable (r 0) 16 := by simpa using out.field 0 16 (by decide)
  have tail := Spend.xSlot (off := 16#64) (n := 8) out (by decide)
  x86_block mapped
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [ite_eq_right (by simpa using more)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), src, tail, ?_⟩
  rw [first, last, distance]
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨dst, ?_⟩
  have head : UserSpan p.writable (r 0) 8 := by simpa using out.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) out (by decide)
  have b := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) a ex head) ex mid
  x86_block b
  rw [ite_eq_left (by simpa using ne)]
  x86_block b
  rw [distance, ite_eq_right (by simpa using nonneg)]
  x86_block b
  x86_frame top
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, rfl, bp,
    rfl, rfl, rfl, rfl, rfl, rfl, Scan.read_eight .., Spend.xSlot access (by decide), ?_⟩
  simp only [StackCopy.cleared, BitVec.add_zero]
  rfl

end BtcLean.Impl.ISA.X86.Verify
