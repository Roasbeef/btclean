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
  * A supplied map checks both header reads and the optional finish store.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core.Output (mark reset clear)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {vec base p stop fs : Word} {w : Area} {m : Memory}
  {bytes : List UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The reader checks the header, clears a nonempty vector and parses
with all accesses checked when a map is supplied. -/
theorem parseVectorWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p bytes.length))
    (header : Need mode (fun a => UserSpan a.readable vec 24 ∧ UserSpan a.writable (vec + 8) 8))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p) (last : r 0 = stop) (arg : r 1 = vec)
    (nonnull : vec ≠ 0) (safe : w.Away vec 24)
    (imageSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (data : DisjointRead vec 24 p bytes.length) :
    ArrivesWith mode ⟨base + 46, r, f, m, fs⟩ (Parsed vec base w fs (reset w m vec) p bytes) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.1]
  refine ⟨fun a h => (access a h).publish, ?_⟩
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  x86_block image
  rw [arg, ite_eq_right (by simpa using nonnull)]
  x86_block image
  simp only [zeroAdd, addZero, arg]
  refine ⟨fun a h => by simpa using (header a h).1.field 0 8 (by decide),
    fun a h => (header a h).1.field 8 8 (by decide), ?_⟩
  obtain ⟨ready, output⟩ := Output.reset_layout layout cursor safe imageSafe data
  have fieldsAt {out} (same : reset w m vec = out) : w.Fields (reset w m vec) out p 0xff :=
    by subst out; exact output
  by_cases empty : readLE (mark w m) (vec + 8) 8 = readLE (mark w m) vec 8
  · rw [ite_eq_left (by simpa [mark] using empty)]
    exact parseWithAccess ex access _ _ ready held (fieldsAt (ite_eq_left empty)) last
  · rw [ite_eq_right (by simpa [mark] using empty)]
    x86_block image 72
    simp only [zeroAdd, arg]
    refine ⟨fun a h => (header a h).2, ?_⟩
    exact parseWithAccess ex access _ _ ready held (fieldsAt (ite_eq_right empty)) last

/-- Starting at the invalid opcode store with a vector, the reader
clears the vector, then parses up to the guard or the capacity check. -/
theorem parseVector (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p) (last : r 0 = stop) (arg : r 1 = vec)
    (nonnull : vec ≠ 0) (safe : w.Away vec 24)
    (imageSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (data : DisjointRead vec 24 p bytes.length) :
    Arrives ⟨base + 46, r, f, m, fs⟩ (Parsed vec base w fs (reset w m vec) p bytes) :=
  parseVectorWithAccess (mode := none) (by simp [Need]) (by simp [Need]) (by simp [Need])
    r f layout held cursor last arg nonnull safe imageSafe data

end BtcLean.Impl.ISA.X86.GetOp
