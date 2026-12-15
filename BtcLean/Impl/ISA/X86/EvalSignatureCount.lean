import BtcLean.Impl.ISA.X86.EvalSignatureShift
import BtcLean.Impl.ISA.Core.Copy

/-!
  # Starting the signature payload loop

  The direct representation stores the active byte count. The
  indirect representation adds 29. In either case adding the
  measured signature length leaves the physical width unchanged.

  Checked claims:
  * At +150 the builder increments the actual four-byte count.
  * Nonempty bounds enter the byte loop at +176 with index zero.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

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

/-- The checked count update adds the exact signature length to
the old field. The loop then starts with the physical input range. -/
theorem countPayload (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (src : r 12 = data)
    (len : r 14 = word n) (hi : r 15 = data + word n)
    (nonempty : 0 < n) (bound : n ≤ 520)
    (size : readLE m (script + 28) 4 = word h)
    (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable (script + 28) 4) :
    CheckedArrives p ⟨base + 150, r, f, m, fs⟩ (fun t =>
      t.pc = base + 176 ∧ t.fsBase = fs ∧
      t.mem = storeLE 4 m (script + 28) (word (h + n)) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = script ∧ t.regs 5 = r 5 ∧
      t.regs 12 = data ∧ t.regs 0 = 0 ∧ t.regs 1 = word n) := by
  have sum : word h + word n = word (h + n) := (BitVec.ofNat_add _ _).symm
  x86_block code
  simp only [dst, len, hi, zeroAdd, size, sum]
  refine ⟨⟨read, write⟩, ?_⟩
  have saved := code.afterStore 4 (word (h + n)) (Payload.textAway write ex)
  x86_block saved
  have delta : data + word n - data = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have ne : data + word n ≠ data := by
    simpa using (mt (Core.Copy.ptr_eq (i := 0) (n := n) data (by omega) (by omega)).mp
      (by omega : n ≠ 0))
  rw [src, hi, delta, ite_eq_right (by simpa using Ne.symm ne)]
  x86_block saved 176
  exact ⟨(ex.2 176 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, dst, rfl, src, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
