import BtcLean.Impl.ISA.X86.BuildWitnessRedeemReturn
import BtcLean.Impl.ISA.X86.CanonicalPushRuntime

/-!
  # What btcd's buildWitnessProgram needs for a nested witness program on x86-64

  For a witness program inside P2SH the helper calls canonicalDataPushScript,
  memequal and ExtractWitnessProgramInfo. The first one calls the runtime, which
  may change every byte that is not protected.

  Checked claims:
  * The runtime keeps the frame of the helper, except its lowest 24 bytes.
  * The linked code stays in place.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {m heap out : Memory}
  {sp vm ptr len cap bp ra w base v : Word} {code : Array (BitVec 8)} {access : Prop} {n : Nat}

/-- The lowest stack byte of the calls of canonicalDataPushScript. -/
def pushFrame (sp : Word) : Word := lowest sp + 216

/-- The return address of canonicalDataPushScript is at the bottom of the frame of the
helper. -/
theorem pushFrame_top (sp : Word) : pushFrame sp + 80 = frame sp := by
  rw [pushFrame, BitVec.add_assoc]
  exact (lowest_at sp).2.1

/-- The protected bytes, and the frame of the helper without its lowest 24 bytes. -/
def helperLive (R : Word → Prop) (sp : Word) : Word → Prop := withObject R (frame sp + 24) 137

/-- A linked symbol in protected bytes outside the stack area of the helper. -/
def Fixed (R : Word → Prop) (sp : Word) (m : Memory) (base : Word) (code : Array (BitVec 8))
    (access : Prop) : Prop :=
  Mapped base code m ∧ access ∧ Span R base code.size ∧ DisjointRead (lowest sp) 457 base code.size

/-- The symbol stays in place. -/
theorem Fixed.after (h : Fixed R sp m base code access)
    (kept : Preserved R (lowest sp) 457 m heap) : Fixed R sp heap base code access :=
  ⟨kept.mapped h.2.2.1 h.2.2.2 h.1, h.2⟩

/-- The symbol is in place for canonicalDataPushScript. -/
theorem Fixed.held (h : Fixed R sp m base code access) :
    CanonicalPush.Held (helperLive R sp) (pushFrame sp) m base code access :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun _ => .inl, h.2.2.2.storeField 216 104 (by decide)⟩

/-- The linked code for a nested witness program. -/
structure NestedCode (p : Permissions) (R : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The function that builds the push of the redeem script. -/
  body : Fixed R sp m btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush
    (UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
  /-- The allocator. -/
  object : Fixed R sp m btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan p.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The type of an array of one byte. -/
  single : Fixed R sp m btcdAMD64TrueTypeBase btcdAMD64TrueType
    (UserSpan p.readable btcdAMD64TrueTypeBase btcdAMD64TrueType.size)
  /-- The function that makes a longer array. -/
  grow : Fixed R sp m btcdAMD64GrowSliceBase btcdAMD64GrowSlice
    (UserSpan p.executable btcdAMD64GrowSliceBase btcdAMD64GrowSlice.size)
  /-- The type of a byte. -/
  byte : Fixed R sp m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)
  /-- The function that copies bytes. -/
  move : Fixed R sp m btcdAMD64MemmoveBase btcdAMD64Memmove
    (UserSpan p.executable btcdAMD64MemmoveBase btcdAMD64Memmove.size)
  /-- The entry of the comparison. -/
  equal : Fixed R sp m btcdAMD64MemEqualBase btcdAMD64MemEqual
    (UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
  /-- The comparison. -/
  compare : Fixed R sp m btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody
    (UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
  /-- The function that takes a witness program apart. -/
  split : Fixed R sp m btcdAMD64ExtractWitnessProgramInfoBase btcdAMD64ExtractWitnessProgramInfo
    (UserSpan p.executable btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size)
  /-- The helper. -/
  build : Fixed R sp m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)

/-- All symbols stay in place. -/
theorem NestedCode.after (h : NestedCode p R sp m) (kept : Preserved R (lowest sp) 457 m heap) :
    NestedCode p R sp heap :=
  ⟨h.body.after kept, h.object.after kept, h.single.after kept, h.grow.after kept,
    h.byte.after kept, h.move.after kept, h.equal.after kept, h.compare.after kept,
    h.split.after kept, h.build.after kept⟩

/-- The code for canonicalDataPushScript. -/
theorem NestedCode.push (h : NestedCode p R sp m) :
    CanonicalPush.Program p (helperLive R sp) (pushFrame sp) m :=
  ⟨h.body.held, h.object.held, h.single.held, h.grow.held, h.byte.held, h.move.held⟩

/-- The frame of the helper keeps its values, except its lowest 24 bytes. -/
def High (sp : Word) (m out : Memory) : Prop :=
  ∀ (off : Word) (n : Nat), 24 ≤ off.toNat → off.toNat + n ≤ 161 →
    readLE out (frame sp + off) n = readLE m (frame sp + off) n

/-- Two steps. -/
theorem High.trans (one : High sp m heap) (two : High sp heap out) : High sp m out :=
  fun off n lo hi => (two off n lo hi).trans (one off n lo hi)

/-- A store in the lowest 24 bytes. -/
theorem High.store {off : Word} (low : off.toNat + 8 ≤ 24) :
    High sp m (storeLE 8 m (frame sp + off) v) := fun d n lo hi => by
  refine DisjointRead.read_field _ _ _ _ _ _ _ ?_
  intro i
  have := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The calls of canonicalDataPushScript. -/
theorem High.pushed (fits : (frame sp).toNat + 161 ≤ 2 ^ 64)
    (kept : Preserved (helperLive R sp) (pushFrame sp) 104 m heap) : High sp m heap := by
  intro off n lo hi
  apply kept
  · refine ⟨?_, fun i lt => .inr ⟨off.toNat - 24 + i, by omega, ?_⟩⟩
    · rw [BitVec.toNat_add]
      omega
    rw [BitVec.add_assoc (frame sp) off, BitVec.add_assoc (frame sp) 24]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [show (24 : Word) = BitVec.ofNat 64 24 from rfl]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [← pushFrame_top, BitVec.add_assoc]
    have := DisjointRead.atOffsets (pushFrame sp) (dst := 0) (src := 80 + off) (width := 104)
      (count := n) (by
        intro i
        have := i.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        change 104 ≤ (2 ^ 64 - 0 + ((80 + off.toNat) % 2 ^ 64 + _) % 2 ^ 64) % 2 ^ 64
        omega)
    rwa [show pushFrame sp + 0 = pushFrame sp from BitVec.add_zero _] at this

/-- The saved words of the helper are in this part. -/
theorem Kept.high (h : Kept m sp vm ptr len cap bp ra w) (same : High sp m out) :
    Kept out sp vm ptr len cap bp ra w :=
  ⟨(same _ _ (by decide) (by decide)).trans h.recv,
    (same _ _ (by decide) (by decide)).trans h.start,
    (same _ _ (by decide) (by decide)).trans h.size,
    (same _ _ (by decide) (by decide)).trans h.most,
    (same _ _ (by decide) (by decide)).trans h.empty,
    (same _ _ (by decide) (by decide)).trans h.saved,
    (same _ _ (by decide) (by decide)).trans h.dest⟩

end BtcLean.Impl.ISA.X86.BuildWitness
