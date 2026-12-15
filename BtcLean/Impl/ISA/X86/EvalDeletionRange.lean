import BtcLean.Impl.ISA.X86.EvalDeletionCopy

/-!
  # The empty and nonempty copy paths

  The first visit reaches a zero-width interval. Subsequent
  visits copy the bytes just parsed. Both routes preserve the
  same script bound, deletion count and pattern pointer.

  Checked claims:
  * When the pointers coincide, no source or destination byte is accessed.
  * Otherwise the indexed loop copies exactly the intervening bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The checked input-pointer test either skips all byte accesses or
copies a nonempty retained fragment from the original script. -/
theorem retainRange (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (src : r 3 = data) (stop : r 12 = data + word n)
    (saved : readLE m sp 8 = atByte) (slot : UserSpan p.readable sp 8)
    (bound : n ≤ 25) (read : UserSpan p.readable data n)
    (write : UserSpan p.writable atByte n) (apart : DisjointRead atByte n data n) :
    CheckedArrives p ⟨base + 221, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n = 0 then 265 else 257) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      Copy.Prefix m t.mem data atByte n n) := by
  x86_block code
  rw [src, stop]
  by_cases zero : n = 0
  · subst n
    rw [ite_eq_left (by simp)]
    exact ⟨(ex.2 265 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rsp, rfl, rfl, rfl, Copy.start⟩
  have ne : data + word n ≠ data := by
    simpa using (mt (Core.Copy.ptr_eq (i := 0) (n := n) data (by omega) (by omega)).mp zero)
  rw [ite_eq_right (by simpa using ne)]
  x86_block code 240
  simp only [rsp, src, stop, zeroAdd, addZero, saved]
  refine ⟨slot, ?_⟩
  have sub : data + word n - data = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [sub]
  let entry : State := ⟨base + 240, put (put (put r 11 atByte) 12 (word n)) 0 0,
    .logic false 0, m, fs⟩
  obtain ⟨t, path, pc, tls, top, _, _, _, _, gone, arg, last, copied⟩ :=
    retainCopy (s := entry) (by omega) bound (Nat.le_refl n) code ex rfl src rfl rfl rfl
      read write apart
  rw [ite_eq_left rfl] at pc
  rw [ite_eq_right zero]
  exact ⟨(ex.2 240 (by decide +kernel)).1, t, path, pc, tls, top.trans rsp,
    gone, arg, last, copied⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
