import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.ParseEntry

/-!
  # The code of btcd's canonicalDataPushScript on x86-64

  For data of 2 to 75 bytes, canonicalDataPushScript builds the push directly.
  It asks the runtime for an array of one byte, stores the length in it, and
  appends the data. All offsets here start at the lowest stack byte of its
  calls. The return address is at offset 80.

  Checked claims:
  * The function asks for the array of one byte.
  * It stores the length and asks for a longer array.
  * It asks for a copy of the data behind the length.
  * It returns the array and a nil error.
-/

namespace BtcLean.Impl.ISA.X86.CanonicalPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {b fs ptr len cap data ra bp : Word}
  {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem above {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush m)
    (safe : DisjointRead b 104 btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (frame : Framed m heap b 104)
    (run : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush heap →
      Framed m heap b 104 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "spill " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     x86_block live))

/-- The first stores: the frame pointer, the data slice and the link of the call. -/
def asked (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (b + 72) (r 5)) (b + 88) (r 0)) (b + 96) (r 3)) b
    (btcdAMD64CanonicalDataPushBase + 115)

/-- For data of 2 to 75 bytes, the function asks for an array of one byte. -/
theorem askByte
    (mapped : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush m)
    (ex : UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (safe : DisjointRead b 104 btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (write : UserSpan p.writable b 104) (stack : r 4 = b + 80)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (b + 80).toNat)
    (small : (r 3 + -2).toNat < (74 : Word).toNat) :
    CheckedArrives p ⟨btcdAMD64CanonicalDataPushBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = b ∧ t.regs 5 = b + 72 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = btcdAMD64TrueTypeBase ∧
      t.mem = asked m b r) := by
  have initial : Framed m m b 104 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (by exact above room)]
  x86_block mapped
  iterate 3
    simp only [zeroAdd, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.reduceNeg, BitVec.reduceAdd]
    spill mapped safe write
  rename_i image kept
  rw [zeroAdd, zeroAdd, ite_eq_left (decide_eq_true small)]
  x86_block image
  rw [show b + 8#64 - 8 = b from BitVec.add_sub_cancel _ _]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The function stores the length and asks for a longer array. -/
theorem askGrow
    (mapped : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush m)
    (ex : UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (read : UserSpan p.readable b 104) (write : UserSpan p.writable b 104)
    (stack : r 4 = b + 8) (size : readLE m (b + 96#64) 8 = len)
    (object : UserSpan p.writable (r 0) 1)
    (safe : DisjointRead (r 0) 1 btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size) :
    CheckedArrives p ⟨btcdAMD64CanonicalDataPushBase + 115, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64GrowSliceBase ∧ t.regs 4 = b ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 3 = len + 1 ∧ t.regs 1 = 1 ∧ t.regs 7 = len ∧ t.regs 6 = btcdAMD64ByteTypeBase ∧
      t.mem = storeLE 8 (storeLE 1 m (r 0) len) b (btcdAMD64CanonicalDataPushBase + 149)) := by
  have initial : Framed m m (r 0) 1 := fun _ _ _ => rfl
  have zero : r 0 + 0 = r 0 := BitVec.add_zero _
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, size, zero]
  refine ⟨Spend.xSlot read (by decide), object, ?_⟩
  have stored := Framed.write (off := 0) (v := len) (width := 1) (by decide) initial
  rw [zero] at stored
  have image := stored.mapped safe mapped
  x86_block image
  rw [show r 4 - 8 = b by rw [stack]; exact BitVec.add_sub_cancel _ _]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, zeroAdd _, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The function keeps the new slice and asks for a copy of the data behind the
length. -/
theorem askCopy
    (mapped : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush m)
    (ex : UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (safe : DisjointRead b 104 btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (read : UserSpan p.readable b 104) (write : UserSpan p.writable b 104)
    (stack : r 4 = b + 8) (at₁ : readLE m (b + 88#64) 8 = data)
    (at₂ : readLE m (b + 96#64) 8 = len) :
    CheckedArrives p ⟨btcdAMD64CanonicalDataPushBase + 149, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemmoveBase ∧ t.regs 4 = b ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 + 1 ∧
      t.regs 3 = data ∧ t.regs 1 = len ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (b + 64) (r 0)) (b + 48) (r 3)) (b + 56)
        (r 1)) b (btcdAMD64CanonicalDataPushBase + 182)) := by
  have initial : Framed m m b 104 := fun _ _ _ => rfl
  x86_block mapped
  iterate 3
    simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write
  rename_i image kept
  simp (disch := decide) only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field, at₁, at₂]
  rw [show b + 8 - 8 = b from BitVec.add_sub_cancel _ _]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The function returns the array and a nil error. -/
theorem leave
    (mapped : Mapped btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush m)
    (ex : UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
    (read : UserSpan p.readable b 104) (stack : r 4 = b + 8)
    (at₁ : readLE m (b + 64#64) 8 = ptr) (at₂ : readLE m (b + 48#64) 8 = len)
    (at₃ : readLE m (b + 56#64) 8 = cap) (saved : readLE m (b + 72#64) 8 = bp)
    (link : readLE m (b + 80#64) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64CanonicalDataPushBase + 182, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = b + 88 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.regs 7 = 0 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64CanonicalDataPushBase
      btcdAMD64CanonicalDataPush.size) := Need.some.mpr ex
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), by rw [link]; exact canonical, link,
    rfl, saved, at₁, at₂, at₃⟩

end BtcLean.Impl.ISA.X86.CanonicalPush
