import BtcLean.Impl.ISA.X86.GetOpBody
import BtcLean.Impl.ISA.Core.Output

/-!
  # The x86-64 reader with a data vector

  The linked code checks whether the previous vector has any contents
  before setting its finish pointer. It does this even for empty scripts.

  Checked claims:
  * With a non-null output vector the reader clears it before parsing.
  * Rejected reads and ordinary opcodes reach the guard check. Complete
    pushes reach the capacity test with a checked payload span.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core.Output (mark reset clear)

set_option maxRecDepth 8192

variable {vec base p stop fs : Word} {w : Area} {m : Memory}
  {bytes : List UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Starting at the invalid opcode store with a vector, the reader
clears the vector, then parses up to the guard or the capacity check. -/
theorem parseVector (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p) (last : r 0 = stop) (arg : r 1 = vec)
    (nonnull : vec ≠ 0) (safe : w.Away vec 24)
    (imageSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (data : DisjointRead vec 24 p bytes.length) :
    Arrives ⟨base + 46, r, f, m, fs⟩ (Parsed vec base w fs (reset w m vec) p bytes) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.1]
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  x86_block image
  rw [arg, ite_eq_right (by simpa using nonnull)]
  x86_block image
  simp only [zeroAdd, addZero, arg]
  obtain ⟨ready, output⟩ := Output.reset_layout layout cursor safe imageSafe data
  have fieldsAt {out} (same : reset w m vec = out) : w.Fields (reset w m vec) out p 0xff :=
    by subst out; exact output
  by_cases empty : readLE (mark w m) (vec + 8) 8 = readLE (mark w m) vec 8
  · rw [ite_eq_left (by simpa [mark] using empty)]
    exact parse _ _ ready held (fieldsAt (ite_eq_left empty)) last
  · rw [ite_eq_right (by simpa [mark] using empty)]
    x86_block image 72
    simp only [zeroAdd, arg]
    exact parse _ _ ready held (fieldsAt (ite_eq_right empty)) last

end BtcLean.Impl.ISA.X86.GetOp
