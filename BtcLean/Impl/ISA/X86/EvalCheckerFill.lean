import BtcLean.Impl.ISA.X86.EvalCheckerNull
import BtcLean.Impl.ISA.X86.EvalEqualPrepare

/-!
  # Populate the empty slot for a rejected signature

  The unallocated branch still stores the third pointer and both
  bounds. The length test rereads both words from the global.

  Checked claims:
  * The three pointer fields remain zero and the caller reaches
    the short-copy branch with the real comparison flags.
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

private def fillPart := isa_region coreAMD64EvalScript 13926 40

/-- The header stores and comparison with length one. -/
def fillCode := fillPart.val

/-- The header preparation occupies 40 bytes at the rejoin. -/
theorem fill_eq : fillCode = region coreAMD64EvalScript 13926 40 := fillPart.property

/-- For the initialized empty vector, the short branch sees length
zero and the caller installs three null pointers in the vacant slot. -/
theorem fillFalse {src slot : Word} (mapped : Mapped base fillCode m)
    (site : base = coreAMD64EvalScriptBase + 13926)
    (ex : UserSpan p.executable base fillCode.size)
    (target : r 1 = 0) (dst : r 3 = slot) (which : r 13 = src)
    (size : r 15 = 0) (head : Output.Header m src 0 0 0)
    (read : UserSpan p.readable src 24) (dest : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 src 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 14099 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = slot ∧ t.regs 1 = 0 ∧ t.regs 13 = 0 ∧
      t.flags = .compare true 0 1 ∧ t.mem = sparePrepared m slot 0 0 := by
  x86_block mapped
  simp only [dst, size, target, zeroAdd, addZero]
  have cap := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨cap, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex cap
  x86_block a
  simp only [dst, zeroAdd, addZero]
  have pair : UserSpan p.writable slot 16 := by simpa using dest.field 0 16 (by decide)
  refine ⟨pair, ?_⟩
  have low : UserSpan p.writable slot 8 := by simpa using dest.field 0 8 (by decide)
  have b := Eval.mapStore (v := 0) a ex low
  have c := Eval.mapStore (v := 0) b ex (dest.field 8 8 (by decide))
  x86_block c
  simp only [which, zeroAdd, addZero]
  have first : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨first, read.field 8 8 (by decide), ?_⟩
  have frame := sparePrepared_frame m slot 0 0
  unfold sparePrepared at frame
  rw [show (0 : Word) + word 0 = 0 from rfl] at frame
  simp only [BitVec.add_zero] at frame
  have gap : DisjointRead slot 24 src 8 := by simpa using away.field 0 8 (by decide)
  have middle : DisjointRead slot 24 (src + 8) 8 := away.field 8 8 (by decide)
  rw [frame _ _ gap, frame _ _ middle, head.1, head.2.1, ite_eq_left (by decide)]
  subst base
  refine ⟨show (coreAMD64EvalScriptBase + 14099).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, dst, target, rfl, rfl, ?_⟩
  simp [sparePrepared, word]

end BtcLean.Impl.ISA.X86.Eval.Checker
