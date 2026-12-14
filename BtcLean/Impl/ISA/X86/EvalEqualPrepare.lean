import BtcLean.Impl.ISA.X86.EvalEqualSlot
import BtcLean.Impl.ISA.X86.EvalPayloadSpareSetup

/-!
  # Preparing the x86-64 comparison vector from its selected global

  The same limit and two-pointer initialization as a spare data
  push precedes the fresh read of the source bounds. Both possible
  lengths take the short copy path.

  Checked claims:
  * The three fields of the spare slot agree with the selected
    capacity and the linked length comparison reaches +18159.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

open Payload (sparePrepared sparePrepared_frame)

private def initPiece := isa_region coreAMD64EvalScript 17955 39

/-- The first block writes three words and compares the source length. -/
def initCode := initPiece.val

/-- The linked preparation begins at the null and allocated rejoin. -/
theorem init_eq : initCode = region coreAMD64EvalScript 17955 39 := initPiece.property

/-- For either available length, the real header writes preserve
the global vector, and the comparison selects the short copy. -/
theorem prepareSlot {src buf ptr slot : Word} {n : Nat}
    (mapped : Mapped base initCode m)
    (site : base = coreAMD64EvalScriptBase + 17955)
    (ex : UserSpan p.executable base initCode.size)
    (target : r 1 = ptr) (dst : r 3 = slot) (which : r 14 = src)
    (size : r 15 = word n) (bound : n ≤ 1)
    (head : Output.Header m src buf (buf + word n) (buf + word n))
    (read : UserSpan p.readable src 24) (dest : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 src 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 18159 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 3 = slot ∧ t.regs 1 = ptr ∧ t.regs 6 = buf ∧ t.regs 14 = word n ∧
      t.flags = .compare true (word n) 1 ∧ t.mem = sparePrepared m slot ptr n := by
  x86_block mapped
  simp only [dst, size, target, zeroAdd, BitVec.add_comm (word n) ptr]
  have cap := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨cap, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex cap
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
  have frame := sparePrepared_frame m slot ptr n
  unfold sparePrepared at frame
  simp only [BitVec.add_zero] at frame
  have gap : DisjointRead slot 24 src 8 := by simpa using away.field 0 8 (by decide)
  have middle : DisjointRead slot 24 (src + 8) 8 := away.field 8 8 (by decide)
  rw [frame _ _ gap, frame _ _ middle, head.1, head.2.1,
    BitVec.add_comm buf, BitVec.add_sub_cancel]
  rw [Tokenizer.word_signed (by omega), ite_eq_left (by simp; omega)]
  subst base
  refine ⟨show (coreAMD64EvalScriptBase + 18159).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, dst, target, rfl, rfl, rfl, ?_⟩
  simp [sparePrepared]

end BtcLean.Impl.ISA.X86.Eval.Equal
