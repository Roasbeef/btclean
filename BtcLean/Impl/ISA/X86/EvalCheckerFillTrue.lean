import BtcLean.Impl.ISA.X86.EvalCheckerFill

/-!
  # Populate the selected slot for an accepted x86-64 signature

  The caller rereads the selected vector before the short copy.

  Checked claims:
  * The three pointers describe the available byte and the source has length one.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

open Payload (sparePrepared sparePrepared_frame)

/-- The supplied destination holds exactly one byte. The interpreter
selects the inline copy with the correct source address and length. -/
theorem fillTrue {src buf ptr slot : Word}
    (mapped : Mapped base fillCode m)
    (site : base = coreAMD64EvalScriptBase + 13926)
    (ex : UserSpan p.executable base fillCode.size)
    (target : r 1 = ptr) (dst : r 3 = slot) (which : r 13 = src)
    (size : r 15 = word 1)
    (head : Output.Header m src buf (buf + word 1) (buf + word 1))
    (read : UserSpan p.readable src 24) (dest : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 src 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 14099 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = slot ∧ t.regs 1 = ptr ∧ t.regs 6 = buf ∧ t.regs 13 = word 1 ∧
      t.flags = .compare true (word 1) 1 ∧ t.mem = sparePrepared m slot ptr 1 := by
  x86_block mapped
  simp only [dst, size, target, zeroAdd, BitVec.add_comm (word 1) ptr]
  have cap := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨cap, ?_⟩
  have a := Eval.mapStore (v := ptr + word 1) mapped ex cap
  x86_block a
  simp only [dst, zeroAdd, addZero]
  have pair : UserSpan p.writable slot 16 := by simpa using dest.field 0 16 (by decide)
  refine ⟨pair, ?_⟩
  have low : UserSpan p.writable slot 8 := by simpa using dest.field 0 8 (by decide)
  have b := Eval.mapStore (v := ptr) a ex low
  have c := Eval.mapStore (v := ptr) b ex (dest.field 8 8 (by decide))
  x86_block c
  simp only [which, zeroAdd, addZero]
  have first : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨first, read.field 8 8 (by decide), ?_⟩
  have frame := sparePrepared_frame m slot ptr 1
  unfold sparePrepared at frame
  simp only [BitVec.add_zero] at frame
  have gap : DisjointRead slot 24 src 8 := by simpa using away.field 0 8 (by decide)
  have middle : DisjointRead slot 24 (src + 8) 8 := away.field 8 8 (by decide)
  rw [frame _ _ gap, frame _ _ middle, head.1, head.2.1,
    BitVec.add_comm buf, BitVec.add_sub_cancel]
  rw [ite_eq_left (by decide)]
  subst base
  refine ⟨show (coreAMD64EvalScriptBase + 14099).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, dst, target, rfl, rfl, rfl, ?_⟩
  simp [sparePrepared]

end BtcLean.Impl.ISA.X86.Eval.Checker
