import BtcLean.Impl.ISA.Core.ReaderFrame

/-!
  # The byte vector passed to GetScriptOp

  The reader first marks the opcode invalid, then clears the vector
  before testing the iterator for exhaustion. A vector can be empty
  and still have an allocation.

  Checked claims:
  * Clearing the vector sets the end of its contents to its data pointer
    and leaves its data pointer and allocation limit intact.
  * Resetting both outputs preserves the script, code, cursor and every
    read disjoint from the opcode and vector header.
  * The three header words survive the parser's later scratch and
    reference writes.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

/-- The three pointers in the caller's byte vector. -/
def Header (m : Memory) (vec buf finish limit : Word) : Prop :=
  readLE m vec 8 = buf ∧ readLE m (vec + 8) 8 = finish ∧ readLE m (vec + 16) 8 = limit

/-- Mark the opcode invalid before checking the previous contents. -/
abbrev mark (w : Area) (m : Memory) := storeLE 4 m w.dst 0xff

/-- An empty vector needs no store. Otherwise the reader resets its finish. -/
def clear (m : Memory) (vec : Word) : Memory :=
  if readLE m (vec + 8) 8 = readLE m vec 8 then m
  else store64 m (vec + 8) (readLE m vec 8)

/-- Memory at the reader's first cursor test with a non-null data argument. -/
abbrev reset (w : Area) (m : Memory) (vec : Word) := clear (mark w m) vec

variable {m out : Memory} {vec buf finish limit base p stop : Word}
  {w : Area} {code : Array (BitVec 8)} {bytes : List UInt8}

/-- A store to the finish field leaves the buffer and limit alone. -/
theorem Header.setFinish (h : Header m vec buf finish limit) (next : Word) :
    Header (store64 m (vec + 8) next) vec buf next limit := by
  have first : Apart (vec + 8) vec 8 := by
    simpa using (DisjointRead.atOffsets vec (dst := 8) (src := 0)
      (width := 8) (count := 8) (by decide))
  have last : Apart (vec + 8) (vec + 16) 8 := DisjointRead.atOffsets vec (by decide)
  exact ⟨(first.read_store _ _).trans h.1, readLE_store64 .., (last.read_store _ _).trans h.2.2⟩

/-- Clearing leaves the vector empty on both branches. -/
theorem Header.cleared (h : Header m vec buf finish limit) :
    Header (clear m vec) vec buf buf limit := by
  rw [clear, h.1, h.2.1]
  split
  · subst finish
    exact h
  · exact h.setFinish buf

/-- Every field survives when all reads inside the header are unchanged. -/
theorem Header.after (h : Header m vec buf finish limit)
    (same : ∀ (i : Nat), i + 8 ≤ 24 →
      readLE out (vec + BitVec.ofNat 64 i) 8 = readLE m (vec + BitVec.ofNat 64 i) 8) :
    Header out vec buf finish limit := by
  have first : readLE out vec 8 = readLE m vec 8 := by simpa using same 0 (by decide)
  exact ⟨first.trans h.1, (same 8 (by decide)).trans h.2.1, (same 16 (by decide)).trans h.2.2⟩

/-- The opcode store followed by vector clearing preserves the allocation. -/
theorem Header.reset (h : Header m vec buf finish limit) (apart : DisjointRead w.dst 4 vec 24) :
    Header (Output.reset w m vec) vec buf buf limit :=
  (h.after (out := mark w m) fun i hi => (apart.field i 8 hi).read_store _ _).cleared

/-- Parser stores to the scratch area and both references preserve the header. -/
theorem Header.kept (h : Header m vec buf finish limit) (safe : w.Away vec 24)
    (keep : w.Kept m out) : Header out vec buf finish limit :=
  h.after fun i hi => keep _ _ ⟨safe.1.field i 8 hi, safe.2.1.field i 8 hi, safe.2.2.field i 8 hi⟩

/-- Clearing an empty or nonempty vector preserves every disjoint read. -/
theorem clear_frame (m : Memory) (vec : Word) : Framed m (clear m vec) vec 24 := by
  unfold clear
  split
  · exact fun _ _ _ => rfl
  · exact Framed.write (by decide) (fun _ _ _ => rfl)

/-- Resetting the two outputs leaves the code, script, and iterator intact.
The opcode is invalid even when the iterator is already exhausted. -/
theorem reset_layout (layout : w.Layout base code m p stop bytes)
    (cursor : readLE m w.iter 8 = p) (safe : w.Away vec 24)
    (image : DisjointRead vec 24 base code.size) (data : DisjointRead vec 24 p bytes.length) :
    w.Layout base code (reset w m vec) p stop bytes ∧
      w.Fields (reset w m vec) (reset w m vec) p 0xff := by
  have fields := layout.1.reset cursor
  have frame := clear_frame (mark w m) vec
  exact ⟨⟨layout.1, layout.2.1, frame.mapped image (layout.mapped fields.1),
    layout.2.2.2.1, (layout.view fields.1).after (fun _ => frame.byte data)⟩,
    fun _ _ _ => rfl, (frame _ _ safe.2.1.flip).trans fields.2.1,
    (frame _ _ safe.2.2.flip).trans fields.2.2⟩

end BtcLean.Impl.ISA.Core.Output
