import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.EngineSetup
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.StackImages

/-!
# The code of btcd's canonicalDataPushScript on RV64

For data of 2 to 75 bytes, btcd's `canonicalDataPushScript` builds the push directly.
It asks the runtime for an array of one byte, stores the length in it, and appends the
data. All offsets here start at the lowest stack byte of the function. Its caller has its
stack pointer at offset 72.

Checked claims:

* `askByte`: the function asks for the array of one byte.
* `askGrow`: it stores the length and asks for a longer array.
* `askCopy`: it asks for a copy of the data behind the length.
* `leave`: it returns the array and a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.CanonicalPush

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {b ptr len cap data ra : Word}

/-- Resume checked execution after a store to an area outside the code. -/
private theorem resume {addr base : Word} {post : State → Prop} {n : Nat}
    (mapped : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush m)
    (safe : DisjointRead base n btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (frame : Framed m heap base n)
    (run : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush heap →
      Framed m heap base n → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "spill " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- The first stores: the link and the data slice. -/
def asked (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (b + 0#64) (r 1)) (b + 0#64) (r 1)) (b + 80#64)
    (r 10)) (b + 88#64) (r 11)

/-- For data of 2 to 75 bytes, the function asks for an array of one byte. -/
theorem askByte
    (mapped : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush m)
    (ex : TextAccess p btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (safe : DisjointRead b 104 btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jumpSafe : DisjointRead b 104 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (write : Span p.writable b 104) (aligned : b.toNat % 8 = 0) (stack : r 2 = b + 72)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (small : (r 11 + -2).toNat < (74 : Word).toNat) :
    CheckedArrives p ⟨btcdRV64CanonicalDataPushBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64CanonicalDataPushBase + 112 ∧
      t.regs 2 = b ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64TrueTypeBase ∧
      t.mem = asked m b r) := by
  have initial : Framed m m b 104 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 2
    spill mapped safe write aligned
    simp (config := { failIfUnchanged := false }) only [stack, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 2
    simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd, store64]
    spill mapped safe write aligned
  rename_i live done
  rw [ite_eq_left (decide_eq_true small)]
  rv_block live
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp [put_apply, BitVec.reduceAdd]

/-- The function stores the length and asks for a longer array. -/
theorem askGrow
    (mapped : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush m)
    (ex : TextAccess p btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jump : Mapped btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline m)
    (jumpEx : TextAccess p btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline.size)
    (read : Span p.readable b 104) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b) (size : readLE m (b + 88) 8 = len) (object : Span p.writable (r 10) 1)
    (safe : DisjointRead (r 10) 1 btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jumpSafe : DisjointRead (r 10) 1 btcdRV64GrowSliceTrampolineBase
      btcdRV64GrowSliceTrampoline.size) :
    CheckedArrives p ⟨btcdRV64CanonicalDataPushBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64GrowSliceBase ∧ t.regs 1 = btcdRV64CanonicalDataPushBase + 136 ∧
      t.regs 2 = b ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = len + 1 ∧
      t.regs 12 = 1 ∧ t.regs 13 = len ∧ t.regs 14 = btcdRV64ByteTypeBase ∧
      t.mem = storeLE 1 m (r 10) len) := by
  have initial : Framed m m (r 10) 1 := fun _ _ _ => rfl
  have zero : r 10 + 0 = r 10 := BitVec.add_zero _
  rv_block mapped
  rw [stack, size]
  have stored := Framed.write (off := 0) (v := len) (width := 1) (by decide) initial
  rw [zero] at stored
  have image := stored.mapped safe mapped
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    ⟨Nat.mod_one _, by simpa using object⟩, ?_⟩
  rv_block image
  have linked := stored.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64GrowSliceTrampolineBase, _, _⟩ _
  rv_block linked
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function keeps the new slice and asks for a copy of the data behind the
length. -/
theorem askCopy
    (mapped : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush m)
    (ex : TextAccess p btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jump : Mapped btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline m)
    (jumpEx : TextAccess p btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline.size)
    (safe : DisjointRead b 104 btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (jumpSafe : DisjointRead b 104 btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline.size)
    (read : Span p.readable b 104) (write : Span p.writable b 104) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b) (at₁ : readLE m (b + 80) 8 = data)
    (at₂ : readLE m (b + 88) 8 = len) :
    CheckedArrives p ⟨btcdRV64CanonicalDataPushBase + 136, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveBase ∧ t.regs 1 = btcdRV64CanonicalDataPushBase + 152 ∧
      t.regs 2 = b ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 + 1 ∧ t.regs 11 = data ∧
      t.regs 12 = len ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (b + 64#64) (r 10)) (b + 48#64) (r 11)) (b + 56#64)
        (r 12)) := by
  have initial : Framed m m b 104 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    spill mapped safe write aligned
  rename_i live done
  simp (disch := decide) only [stack, DisjointRead.read_field, at₁, at₂]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64MemmoveTrampolineBase, _, _⟩ _
  rv_block linked
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The function returns the array and a nil error. -/
theorem leave
    (mapped : Mapped btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush m)
    (ex : TextAccess p btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush.size)
    (read : Span p.readable b 104) (aligned : b.toNat % 8 = 0) (stack : r 2 = b)
    (at₁ : readLE m (b + 64) 8 = ptr) (at₂ : readLE m (b + 48) 8 = len)
    (at₃ : readLE m (b + 56) 8 = cap) (link : readLE m b 8 = ra)
    (even : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64CanonicalDataPushBase + 152, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = b + 72 ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧ t.regs 11 = len ∧
      t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => TextAccess p btcdRV64CanonicalDataPushBase
      btcdRV64CanonicalDataPush.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, at₁, at₂, at₃, link]
  iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩, even, rfl, trivial, rfl, rfl, rfl,
    trivial⟩

end BtcLean.Impl.ISA.RV64.CanonicalPush
