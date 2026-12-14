import BtcLean.Impl.ISA.X86.EvalInsertSave

/-!
  # The linked Core prevector has room for the marker

  The caller passes the current end of the direct representation.
  The size field has no external-storage bias in this branch.

  Checked claims:
  * The checked size comparison selects direct storage.
  * At most 27 occupied bytes avoids the growth call.
  * The insertion offset equals the measured byte count.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

/-- The active direct size and the insertion point at its end
give the same byte count, and both full-vector branches are skipped. -/
theorem room (code : Mapped base coreAMD64PrevectorInsert m)
    (ex : UserSpan p.executable base coreAMD64PrevectorInsert.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 56)
    (dst : r 7 = script) (pos : r 3 = script + word n)
    (small : n < 28) (size : readLE m (script + 28) 4 = word n)
    (access : UserSpan p.readable (script + 28) 4)
    (tls : UserSpan p.readable (fs + 40) 8) :
    CheckedArrives p ⟨base + 21, r, f, m, fs⟩ (fun t =>
      t.pc = base + 56 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 8) (readLE m (fs + 40) 8) ∧
      t.regs 4 = sp ∧ t.regs 3 = word n ∧ t.regs 2 = word n ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = word n ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have zx := Count.zeroWord (n := n) (by omega)
  have sx := Tokenizer.extend_small (n := n) (by omega)
  have diff : script + word n - script = word n :=
    by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [zeroAdd, dst, top]
  rw [size]
  refine ⟨access, tls, Spend.xSlot write (by decide), ?_⟩
  have held := code.afterStore 8 (readLE m (fs + 40) 8)
    ((Payload.textAway write ex).storeField 8 8 (by decide))
  x86_block held
  rw [Barrier.above, ite_eq_right (by simp [word]; omega)]
  x86_block held
  rw [pos, dst, diff, ite_eq_right (by simp [word, ← BitVec.toNat_inj]; omega)]
  refine ⟨(ex.2 56 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, zx, rfl, rfl, sx, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
