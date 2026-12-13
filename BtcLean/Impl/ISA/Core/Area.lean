import BtcLean.Impl.ISA.Core.ScriptRange

/-!
  # Writable locations in the body of Core's token reader

  The two output references point to an eight-byte iterator and a
  four-byte opcode. Between the prologue and the guard check the
  no-copy path may also write the low 24 bytes of the local frame.
  This covers the RV64 little-endian scratch copies.

  Checked claims:
  * Writing the invalid marker, moving the iterator and committing an
    opcode update only their own fields.
  * Stores within the scratch area preserve both output fields.
  * Each write preserves the original code and script in disjoint memory.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The three writable regions of GetScriptOp with null data output,
after it saves the caller and before it restores the caller. -/
structure Area where
  /-- The address of the local scratch bytes. -/
  sp : Word
  /-- The caller's iterator reference. -/
  iter : Word
  /-- The caller's opcode reference. -/
  dst : Word

namespace Area

/-- No two writable regions overlap. -/
def Separate (w : Area) : Prop :=
  DisjointRead w.sp 24 w.iter 8 ∧ DisjointRead w.sp 24 w.dst 4 ∧ Apart w.iter w.dst 4

/-- A read does not overlap any of the three writable regions. -/
def Away (w : Area) (p : Word) (n : Nat) : Prop :=
  DisjointRead w.sp 24 p n ∧ Apart w.iter p n ∧ DisjointRead w.dst 4 p n

/-- The original memory is unchanged outside these regions. -/
def Kept (w : Area) (m out : Memory) : Prop :=
  ∀ a n, w.Away a n → readLE out a n = readLE m a n

/-- The current values of both output fields and the frame guarantee. -/
def Fields (w : Area) (m out : Memory) (cursor : Word) (op : UInt8) : Prop :=
  w.Kept m out ∧ readLE out w.iter 8 = cursor ∧ readLE out w.dst 4 = word op.toNat

/-- A fixed script range and linked code in the original memory. -/
def Layout (w : Area) (base : Word) (code : Array (BitVec 8)) (m : Memory)
    (p stop : Word) (bytes : List UInt8) : Prop :=
  w.Separate ∧ w.Away base code.size ∧ Text.Mapped base code m ∧
    w.Away p bytes.length ∧ ScriptRange m p stop bytes

variable {w : Area} {m out : Memory} {cursor p stop base : Word} {op : UInt8}
  {code : Array (BitVec 8)} {bytes : List UInt8} {n i : Nat}

/-- Each byte of a disjoint range retains its original value. -/
theorem Kept.byte (keep : w.Kept m out) (safe : w.Away p n) (hi : i < n) :
    out (p + word i) = m (p + word i) := by
  have eq := keep (p + word i) 1 ⟨safe.1.field i 1 (by omega),
    safe.2.1.field i 1 (by omega), safe.2.2.field i 1 (by omega)⟩
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The mapped symbol survives all writes covered by the frame. -/
theorem Layout.mapped (layout : w.Layout base code m p stop bytes) (keep : w.Kept m out) :
    Text.Mapped base code out :=
  fun i hi => (keep.byte layout.2.1 hi).trans (layout.2.2.1 i hi)

/-- The original script range remains readable with the same contents. -/
theorem Layout.view (layout : w.Layout base code m p stop bytes) (keep : w.Kept m out) :
    ScriptRange out p stop bytes :=
  layout.2.2.2.2.after (fun _ hi => keep.byte layout.2.2.2.1 hi)

private theorem store_opcode (m : Memory) (a : Word) (op : UInt8) :
    readLE (storeLE 4 m a (word op.toNat)) a 4 = word op.toNat := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have small : word op.toNat = op.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  rw [small]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  bv_decide

/-- Resetting the opcode to OP_INVALIDOPCODE leaves the original cursor intact. -/
theorem Separate.reset (sep : w.Separate) (start : readLE m w.iter 8 = p) :
    w.Fields m (storeLE 4 m w.dst 0xff) p 0xff :=
  ⟨fun _ _ h => h.2.2.read_store _ _, (sep.2.2.flip.read_store _ _).trans start,
    store_opcode _ _ 0xff⟩

/-- Assigning the iterator preserves the current opcode. -/
theorem Fields.advance (h : w.Fields m out cursor op) (sep : w.Separate) (q : Word) :
    w.Fields m (store64 out w.iter q) q op :=
  ⟨fun a n safe => (safe.2.1.read_store _ _).trans (h.1 a n safe),
    readLE_store64 .., (sep.2.2.read_store _ _).trans h.2.2⟩

/-- Publishing a successful opcode preserves the final iterator. -/
theorem Fields.commit (h : w.Fields m out cursor op) (sep : w.Separate) (b : UInt8) :
    w.Fields m (storeLE 4 out w.dst (word b.toNat)) cursor b :=
  ⟨fun a n safe => (safe.2.2.read_store _ _).trans (h.1 a n safe),
    (sep.2.2.flip.read_store _ _).trans h.2.1, store_opcode ..⟩

/-- Scratch writes preserve both fields and the caller's outside reads. -/
theorem Fields.scratch (h : w.Fields m out cursor op) (sep : w.Separate)
    {offset v : Word} {k : Nat} (fit : offset.toNat + k ≤ 24) :
    w.Fields m (storeLE k out (w.sp + offset) v) cursor op := by
  have same (a : Word) (n : Nat) (safe : DisjointRead w.sp 24 a n) :
      readLE (storeLE k out (w.sp + offset) v) a n = readLE out a n := by
    have field := safe.storeField offset.toNat k fit
    rw [show BitVec.ofNat 64 offset.toNat = offset by simp] at field
    exact field.read_store _ _
  exact ⟨fun a n safe => (same a n safe.1).trans (h.1 a n safe),
    (same _ _ sep.1).trans h.2.1, (same _ _ sep.2.1).trans h.2.2⟩

end Area
end BtcLean.Impl.ISA.Core
