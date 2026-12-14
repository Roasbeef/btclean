import BtcLean.Impl.ISA.X86.EvalPayloadSpareRequest

/-!
  # Preparing a vacant x86-64 main stack slot

  The in-place branch initializes the payload limit before both cursors.
  It reloads the source and the length from the reader after the stores.

  Checked claims:
  * Initialization changes only the selected slot and publishes its limit.
  * The linked comparison selects the inline copy exactly for one byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open VectorFrame (zeroAdd addZero)
open Numeric (handler)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs buf ptr elt stack limit a : Word} {tail bytes : List UInt8} {count n : Nat}
  {t : State}

/-- The saved registers keep the frame, destination slot, script pointer
and byte count across the two calls in the spare-capacity branch. -/
def SpareSaved (r : Nat → Word) (sp elt script : Word) (n : Nat) : Prop :=
  r 5 = sp + 1840 ∧ r 3 = elt ∧ r 12 = script ∧ r 13 = word n

/-- Both cursors start at the allocation after the limit and SIMD stores. -/
def sparePrepared (m : Memory) (elt ptr : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (elt + 16#64) (ptr + word n)) (elt + 0#64) ptr)
    (elt + 8#64) ptr

/-- Only the 24 bytes at the old end of the stack can change. -/
theorem sparePrepared_frame (m : Memory) (elt ptr : Word) (n : Nat) :
    Framed m (sparePrepared m elt ptr n) elt 24 := by
  unfold sparePrepared
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The empty slot now points to a buffer of exactly the requested size. -/
theorem spareInitial (m : Memory) (elt ptr : Word) (n : Nat) :
    Output.Header (sparePrepared m elt ptr n) elt ptr ptr (ptr + word n) := by
  unfold Output.Header sparePrepared
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero elt]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight ..
  · iterate 2 rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight ..

/-- After the allocation, the checked header initialization and comparison
choose the one-byte path or the bulk copy with the actual source length. -/
theorem sparePrepare {script : Word} (mapped : Mapped base handler m)
    (top : r 4 = sp) (held : SpareSaved r sp elt script n) (alloc : r 0 = ptr)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable elt 24)
    (away : DisjointRead elt 24 sp 1848)
    (src : readLE m (sp + 288#64) 8 = buf)
    (stop : readLE m (sp + 296#64) 8 = buf + word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (target : (base + 7077).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 730, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then base + 7077 else base + 779) ∧ t.fsBase = fs ∧
      SpareSaved t.regs sp elt script n ∧ t.regs 4 = sp ∧ t.regs 1 = ptr ∧ t.regs 6 = buf ∧
      t.flags = .compare true (word n) 1 ∧ t.mem = sparePrepared m elt ptr n) := by
  obtain ⟨bp, dst, obj, arg⟩ := held
  x86_block mapped
  simp only [dst, arg, alloc, zeroAdd, BitVec.add_comm (word n) ptr]
  have tail := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex tail
  x86_block a
  simp only [dst, zeroAdd, addZero]
  have pair : UserSpan p.writable elt 16 := by simpa using dest.field 0 16 (by decide)
  refine ⟨pair, ?_⟩
  have lo : UserSpan p.writable elt 8 := by simpa using dest.field 0 8 (by decide)
  have b := Eval.mapStore (v := ptr) a ex lo
  have c := Eval.mapStore (v := ptr) b ex (Spend.xSlot (off := 8#64) (n := 8) dest (by decide))
  x86_block c
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  have fresh := sparePrepared_frame m elt ptr n
  unfold sparePrepared at fresh
  simp only [BitVec.add_zero] at fresh
  rw [fresh _ _ (away.field 296 8 (by decide)), fresh _ _ (away.field 288 8 (by decide)),
    stop, src]
  have diff : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have one : (1 : Word).toInt = 1 := rfl
  rw [diff, Tokenizer.word_signed (by omega), one]
  simp only [show (decide ((n : Int) ≤ 1) = true) = (n = 1) from propext (by simp; omega)]
  have valid : (if n = 1 then base + 7077 else base + 779).toNat < 2 ^ 47 := by
    split
    · exact target
    · exact (ex.2 779 (by decide +kernel)).1
  refine ⟨valid, _, .refl, rfl, rfl, ?_, top, rfl, rfl, rfl, by simp [sparePrepared]⟩
  exact ⟨bp, dst, obj, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
