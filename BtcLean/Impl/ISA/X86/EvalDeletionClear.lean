import BtcLean.Impl.ISA.X86.EvalDeletionSize

/-!
  # The inline FindAndDelete result and script bounds

  All 25 input bytes fit in the original small object. The two
  aligned stores clear the local result, then the direct branch
  publishes the starting cursor.

  Checked claims:
  * The result occupies 32 distinct scratch bytes below the guard.
  * The linked script count selects its inline start and end.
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

/-- The result object is cleared before the first cursor store. -/
def started (m : Memory) (sp script : Word) : Memory :=
  let a := storeLE 8 (storeLE 8 m (sp + 80) 0) (sp + 88) 0
  let b := storeLE 8 (storeLE 8 a (sp + 96) 0) (sp + 104) 0
  storeLE 8 b (sp + 72) script

/-- With an input count of 25 the reached direct branch starts at the
inline data and computes its actual one-past-end pointer. -/
theorem clear (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (first : r 7 = script)
    (write : UserSpan p.writable sp 184)
    (lo : (sp + 80).toNat % 16 = 0) (hi : (sp + 96).toNat % 16 = 0)
    (count : readLE m (script + 28) 4 = word 25)
    (read : UserSpan p.readable (script + 28) 4) :
    CheckedArrives p ⟨base + 60, r, f, m, fs⟩ (fun t =>
      t.pc = base + 112 ∧ t.fsBase = fs ∧ t.mem = started m sp script ∧
      t.regs 4 = sp ∧ t.regs 12 = script ∧ t.regs 14 = r 6 ∧
      t.regs 15 = script + 25) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [zeroAdd, rsp, first, count, lo, true_and]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have a := (code.afterStore 8 0 (safe.storeField 80 8 (by decide))).afterStore 8 0
    (safe.storeField 88 8 (by decide))
  x86_block a
  simp only [zeroAdd, rsp, hi, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 96 8 (by decide))).afterStore 8 0
    (safe.storeField 104 8 (by decide))
  x86_block b
  x86_block b
  simp only [zeroAdd, rsp, first]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 script (safe.storeField 72 8 (by decide))
  x86_block c
  simp only [zeroAdd, first]
  exact ⟨(ex.2 112 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
