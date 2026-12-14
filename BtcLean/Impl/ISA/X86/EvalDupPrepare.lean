import BtcLean.Impl.ISA.X86.EvalDupRequest
import BtcLean.Impl.ISA.X86.EvalPayloadSpareSetup

/-!
  # Preparing Core's x86-64 OP_DUP copy

  After operator new returns, the handler records the allocation's
  capacity and sets both temporary cursors to its start. The length
  for the next branch comes from reloading the inherited header.

  Checked claims:
  * The temporary retains exactly the allocated capacity.
  * A one-byte item branches to the cold block. Longer items take
    the memmove path.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr old stack buf script : Word} {n : Nat}

open Payload (sparePrepared sparePrepared_frame)

/-- At either copy branch the temporary has two equal cursors
and the source registers name the inherited data and length. -/
theorem prepare (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (aligned : sp.toNat % 16 = 0)
    (alloc : r 0 = ptr) (len : r 3 = word n) (slot : r 13 = old)
    (dest : UserSpan p.writable sp 1848) (src : UserSpan p.readable old 24)
    (away : DisjointRead (sp + 736#64) 24 old 24)
    (start : readLE m old 8 = buf) (stop : readLE m (old + 8#64) 8 = buf + word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (target : (base + 3007).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 93, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then base + 3007 else base + 143) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 1 = ptr ∧ t.regs 6 = buf ∧ t.regs 0 = word n ∧
      t.flags = .compare true (word n) 1 ∧ t.mem = sparePrepared m (sp + 736#64) ptr n) := by
  x86_block mapped
  simp only [bp, len, alloc, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_comm (word n) ptr]
  refine ⟨Spend.xSlot dest (by decide), ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex
    (Spend.xSlot (off := 752#64) (n := 8) dest (by decide))
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), alignedTemp aligned, ?_⟩
  have b := Eval.mapStore (v := ptr) a ex (Spend.xSlot (off := 736#64) (n := 8) dest (by decide))
  have c := Eval.mapStore (v := ptr) b ex (Spend.xSlot (off := 744#64) (n := 8) dest (by decide))
  x86_block c
  simp only [slot, zeroAdd, addZero]
  have initial : UserSpan p.readable old 8 := by simpa using src.field 0 8 (by decide)
  refine ⟨initial, Spend.xSlot src (by decide), ?_⟩
  have visit := sparePrepared_frame m (sp + 736#64) ptr n
  have hd := visit _ _ (away.field 0 8 (by decide))
  have tl := visit _ _ (away.field 8 8 (by decide))
  simp only [sparePrepared, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hd tl
  have plain : (8 : Word) = 8#64 := rfl
  rw [show old + 8 = old + 8#64 by rw [plain], tl, hd, stop, start]
  have diff : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have one : (1 : Word).toInt = 1 := rfl
  rw [diff, Tokenizer.word_signed (by omega), one]
  simp only [show (decide ((n : Int) ≤ 1) = true) = (n = 1) from propext (by simp; omega)]
  have valid : (if n = 1 then base + 3007 else base + 143).toNat < 2 ^ 47 := by
    split
    · exact target
    · exact (ex.2 143 (by decide +kernel)).1
  exact ⟨valid, _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl, rfl, rfl,
    by simp [sparePrepared, BitVec.add_assoc]⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
