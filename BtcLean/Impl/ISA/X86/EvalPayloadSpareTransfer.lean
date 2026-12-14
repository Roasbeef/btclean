import BtcLean.Impl.ISA.X86.EvalPayloadSpareSetup

/-!
  # Two checked paths copy into a vacant x86-64 stack slot

  The one-byte move is in a cold block of EvalScript. The longer path
  passes the destination, source and size to the linked import.

  Checked claims:
  * One byte reaches the publication block by checked instructions alone.
  * The bulk path pushes its own link and reloads the destination on return.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)
open Numeric (handler)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs buf ptr elt a : Word} {bytes : List UInt8} {n : Nat} {t : State}

private def piece := isa_region coreAMD64EvalScript 8171 16

/-- The inline copy starts with the second test of the comparison flags. -/
def spareByte := piece.val

/-- The 16 instruction bytes are cut from the linked EvalScript image. -/
theorem spareByte_eq : spareByte = region coreAMD64EvalScript 8171 16 := piece.property

variable {script : Word}

/-- A one-byte payload goes straight from the reader to the new allocation. -/
theorem spareInline (mapped : Mapped (base + 7077) spareByte m)
    (held : SpareSaved r sp elt script 1) (top : r 4 = sp)
    (reg : r 1 = ptr) (src : r 6 = buf)
    (source : UserSpan p.readable buf 1) (dest : UserSpan p.writable ptr 1)
    (apart : DisjointRead ptr 1 buf 1) (next : (base + 793).toNat < 2 ^ 47)
    (ex : UserSpan p.executable (base + 7077) spareByte.size) :
    CheckedArrives p ⟨base + 7077, r, .compare true (word 1) 1, m, fs⟩ (fun t =>
      t.pc = base + 793 ∧ t.fsBase = fs ∧ SpareSaved t.regs sp elt script 1 ∧
      t.regs 4 = sp ∧ t.regs 1 = ptr ∧ Core.Copy.Prefix m t.mem buf ptr 1 1) := by
  generalize line : base + 7077 = whereAt at mapped ex ⊢
  rw [← BitVec.add_zero whereAt]
  x86_block mapped
  x86_block mapped
  simp only [src, reg, zeroAdd, addZero]
  refine ⟨source, dest, ?_⟩
  have a := Eval.mapStore (v := readLE m buf 1) mapped ex dest
  x86_block a
  rw [← line, BitVec.add_assoc]
  refine ⟨next, _, .refl, rfl, rfl, ?_, top, reg, ?_⟩
  · simp (config := { decide := true }) only [SpareSaved, put_apply, ↓reduceIte]
    exact held
  · have copy := (Core.Copy.start (m := m)).advance apart (by decide) (by decide)
    simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using copy

/-- The bulk copy pushes the return link at offset 1884 of EvalScript. -/
theorem spareCall (mapped : Mapped base handler m)
    (held : SpareSaved r sp elt script n) (top : r 4 = sp)
    (reg : r 1 = ptr) (src : r 6 = buf)
    (write : UserSpan p.writable (sp - 8) 8)
    (target : (base + -8189958).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 779, r, f, m, fs⟩ (fun t =>
      t.pc = base + -8189958 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = ptr ∧ t.regs 6 = buf ∧ t.regs 2 = word n ∧
      SpareSaved t.regs sp elt script n ∧ t.mem = storeLE 8 m (sp - 8) (base + 790)) := by
  x86_block mapped
  simp only [top]
  refine ⟨write, target, _, .refl, rfl, rfl, rfl, reg, src, held.2.2.2, ?_, rfl⟩
  simp (config := { decide := true }) only [SpareSaved, put_apply, ↓reduceIte]
  exact held

/-- The load of the returned destination joins the one-byte path. -/
theorem spareResume (mapped : Mapped base handler m)
    (held : SpareSaved r sp elt script n) (top : r 4 = sp) (reg : r 0 = ptr)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 790, r, f, m, fs⟩ (fun t =>
      t.pc = base + 793 ∧ t.fsBase = fs ∧ SpareSaved t.regs sp elt script n ∧
      t.regs 4 = sp ∧ t.regs 1 = ptr ∧ t.mem = m) := by
  x86_block mapped 793
  have valid := (ex.2 793 (by decide +kernel)).1
  refine ⟨valid, _, .refl, rfl, rfl, ?_, top, reg, rfl⟩
  simp (config := { decide := true }) only [SpareSaved, put_apply, ↓reduceIte]
  exact held

end BtcLean.Impl.ISA.X86.Eval.Payload
