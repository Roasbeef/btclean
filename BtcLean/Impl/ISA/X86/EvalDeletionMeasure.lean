import BtcLean.Impl.ISA.X86.EvalDeletionSave
import BtcLean.Impl.ISA.Spend.SignatureCapacity

/-!
  # Reading the push representation in FindAndDelete

    The push object's count is at offset 28 in either representation.
  The scratch pointer and saved stack guard must be separate from that
  field to recover the actual physical count.

  Checked claims:
  * The first argument and the guard are stored in the fresh frame.
  * The linked load and compare reach +49 with both size candidates.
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

/-- The incoming script pointer and guard occupy distinct spills. -/
def initialized (m : Memory) (sp script guard : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 16) script) (sp + 120) guard

/-- The checked entry writes the pointer and guard, loads the push size
and forms its alternative with 29 subtracted before comparing with 28. -/
theorem measure (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (input : r 7 = script) (arg : r 6 = data)
    (write : UserSpan p.writable sp 184)
    (tls : UserSpan p.readable (fs + 40) 8) (value : readLE m (fs + 40) 8 = guard)
    (safe : DisjointRead sp 184 (fs + 40) 8)
    (count : readLE m (data + 28) 4 = word n) (limit : n ≤ 784)
    (read : UserSpan p.readable (data + 28) 4)
    (gap : DisjointRead sp 184 (data + 28) 4) :
    CheckedArrives p ⟨base + 21, r, f, m, fs⟩ (fun t =>
      t.pc = base + 49 ∧ t.fsBase = fs ∧ t.mem = initialized m sp script guard ∧
      t.regs 4 = sp ∧ t.regs 7 = script ∧ t.regs 6 = data ∧ t.regs 0 = word n ∧
      t.regs 2 = ((word n + -29).truncate 32).zeroExtend 64 ∧
      t.flags = Flags.compare false (word n) 28) := by
  have keep := Payload.textAway write ex
  x86_block code
  simp only [rsp, input, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 script (keep.storeField 16 8 (by decide))
  x86_block a
  simp only [rsp, zeroAdd, (safe.storeField 16 8 (by decide)).read_store, value]
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 guard (keep.storeField 120 8 (by decide))
  x86_block b 49
  simp only [arg, zeroAdd, (gap.storeField 120 8 (by decide)).read_store,
    (gap.storeField 16 8 (by decide)).read_store, count, (Spend.signatureWord limit).1]
  exact ⟨read, (ex.2 49 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, input,
    arg, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
