import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemReturn
import BtcLean.Impl.ISA.RV64.CanonicalPushRuntime
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny

/-!
# What btcd's buildWitnessProgram needs for a nested witness program on RV64

For a witness program inside P2SH, `buildWitnessProgram` calls `canonicalDataPushScript`,
`memequal` and `ExtractWitnessProgramInfo`. The first one calls the runtime, which may
change every byte that is not protected.

Checked claims:

* `High.pushed`: the runtime keeps the frame of the function, except the three words above
  the return address.
* `NestedCode.after`: the linked code stays in place.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {m heap out : Memory}
  {sp vm ptr len cap ra bit base v : Word} {code : Array (BitVec 8)} {access : Prop}

/-- The lowest stack byte of the calls of `canonicalDataPushScript`. -/
def pushFrame (sp : Word) : Word := lowest sp + 280

/-- The frame of `canonicalDataPushScript` ends at the return address of the function. -/
theorem pushFrame_top (sp : Word) : pushFrame sp + 72 = sp := by
  rw [pushFrame, BitVec.add_assoc]
  exact (lowest_at sp).1

/-- The protected bytes, and the frame of the function without its lowest 32 bytes. -/
def helperLive (R : Word → Prop) (sp : Word) : Word → Prop := withObject R (sp + 32) 121

/-- A linked symbol in protected bytes outside the stack area of the function. -/
def Fixed (R : Word → Prop) (sp : Word) (m : Memory) (base : Word) (code : Array (BitVec 8))
    (access : Prop) : Prop :=
  Mapped base code m ∧ access ∧ Span R base code.size ∧ DisjointRead (lowest sp) 505 base code.size

/-- The symbol stays in place. -/
theorem Fixed.after (h : Fixed R sp m base code access)
    (kept : Preserved R (lowest sp) 505 m heap) : Fixed R sp heap base code access :=
  ⟨kept.mapped h.2.2.1 h.2.2.2 h.1, h.2⟩

/-- The symbol is in place for `canonicalDataPushScript`. -/
theorem Fixed.held (h : Fixed R sp m base code access) :
    CanonicalPush.Held (helperLive R sp) (pushFrame sp) m base code access :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun _ => .inl, h.2.2.2.storeField 280 104 (by decide)⟩

/-- An executable symbol. -/
abbrev FixedText (p : Permissions) (R : Word → Prop) (sp : Word) (m : Memory) (base : Word)
    (code : Array (BitVec 8)) : Prop :=
  Fixed R sp m base code (TextAccess p base code.size)

/-- The linked code for a nested witness program. -/
structure NestedCode (p : Permissions) (R : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The function that builds the push of the redeem script. -/
  body : FixedText p R sp m btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush
  /-- The trampoline to the allocator. -/
  toObject : FixedText p R sp m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  /-- The allocator. -/
  object : FixedText p R sp m btcdRV64NewObjectBase btcdRV64NewObject
  /-- The type of an array of one byte. -/
  single : Fixed R sp m btcdRV64TrueTypeBase btcdRV64TrueType
    (Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size)
  /-- The trampoline to the function that makes a longer array. -/
  toGrow : FixedText p R sp m btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline
  /-- The function that makes a longer array. -/
  grow : FixedText p R sp m btcdRV64GrowSliceBase btcdRV64GrowSlice
  /-- The type of a byte. -/
  byte : Fixed R sp m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
  /-- The trampoline to the function that copies bytes. -/
  toMove : FixedText p R sp m btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline
  /-- The function that copies bytes. -/
  move : FixedText p R sp m btcdRV64MemmoveBase btcdRV64Memmove
  /-- The trampoline to the comparison. -/
  toEqual : FixedText p R sp m btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline
  /-- The comparison. -/
  equal : FixedText p R sp m btcdRV64MemEqualBase btcdRV64MemEqual
  /-- The comparison does not use the vector unit. -/
  scalar : m Execute.vectorFlag = 0 ∧ p.readable Execute.vectorFlag ∧
    Span R Execute.vectorFlag 1 ∧ DisjointRead (lowest sp) 505 Execute.vectorFlag 1
  /-- The function that takes a witness program apart. -/
  split : FixedText p R sp m btcdRV64ExtractWitnessProgramInfoBase
    btcdRV64ExtractWitnessProgramInfo
  /-- The function itself. -/
  build : FixedText p R sp m btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram

/-- All symbols stay in place. -/
theorem NestedCode.after (h : NestedCode p R sp m) (kept : Preserved R (lowest sp) 505 m heap) :
    NestedCode p R sp heap :=
  ⟨h.body.after kept, h.toObject.after kept, h.object.after kept, h.single.after kept,
    h.toGrow.after kept, h.grow.after kept, h.byte.after kept, h.toMove.after kept,
    h.move.after kept, h.toEqual.after kept, h.equal.after kept,
    ⟨by
      have := kept.byte h.scalar.2.2.1 h.scalar.2.2.2 (i := 0) (by decide)
      rw [show Execute.vectorFlag + BitVec.ofNat 64 0 = Execute.vectorFlag from
        BitVec.add_zero _] at this
      exact this.trans h.scalar.1, h.scalar.2⟩, h.split.after kept, h.build.after kept⟩

/-- The code for `canonicalDataPushScript`. -/
theorem NestedCode.push (h : NestedCode p R sp m) :
    CanonicalPush.Program p (helperLive R sp) (pushFrame sp) m :=
  ⟨h.body.held, h.toObject.held, h.object.held, h.single.held, h.toGrow.held, h.grow.held,
    h.byte.held, h.toMove.held, h.move.held⟩

/-- The frame of the function keeps its values, except the three words above the return
address. -/
def High (sp : Word) (m out : Memory) : Prop :=
  readLE out sp 8 = readLE m sp 8 ∧
  ∀ (off : Word) (n : Nat), 32 ≤ off.toNat → off.toNat + n ≤ 153 →
    readLE out (sp + off) n = readLE m (sp + off) n

/-- Two steps. -/
theorem High.trans (one : High sp m heap) (two : High sp heap out) : High sp m out :=
  ⟨two.1.trans one.1, fun off n lo hi => (two.2 off n lo hi).trans (one.2 off n lo hi)⟩

/-- A store in the three words above the return address. -/
theorem High.store {off : Word} (low : 8 ≤ off.toNat ∧ off.toNat + 8 ≤ 32) :
    High sp m (storeLE 8 m (sp + off) v) := by
  have miss (d : Word) (n : Nat) (lo : d.toNat + n ≤ off.toNat ∨ 32 ≤ d.toNat)
      (hi : d.toNat + n ≤ 153) :
      readLE (storeLE 8 m (sp + off) v) (sp + d) n = readLE m (sp + d) n := by
    refine DisjointRead.read_field _ _ _ _ _ _ _ ?_
    intro i
    have := i.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, fun d n lo hi => miss d n (.inr lo) hi⟩
  have := miss 0 8 (.inl low.1) (by decide)
  rwa [show sp + 0 = sp from BitVec.add_zero sp] at this

/-- The calls of `canonicalDataPushScript`. -/
theorem High.pushed (fits : sp.toNat + 153 ≤ 2 ^ 64)
    (kept : Preserved (helperLive R sp) (pushFrame sp) 104 m heap)
    (link : readLE heap (pushFrame sp + 72) 8 = readLE m (pushFrame sp + 72) 8) :
    High sp m heap := by
  rw [pushFrame_top] at link
  refine ⟨link, fun off n lo hi => ?_⟩
  apply kept
  · refine ⟨?_, fun i lt => .inr ⟨off.toNat - 32 + i, by omega, ?_⟩⟩
    · rw [BitVec.toNat_add]
      omega
    rw [BitVec.add_assoc sp off, BitVec.add_assoc sp 32]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [show (32 : Word) = BitVec.ofNat 64 32 from rfl]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have := DisjointRead.atOffsets (pushFrame sp) (dst := 0) (src := 72 + off) (width := 104)
      (count := n) (by
        intro i
        have := i.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        change 104 ≤ (2 ^ 64 - 0 + ((72 + off.toNat) % 2 ^ 64 + _) % 2 ^ 64) % 2 ^ 64
        omega)
    rwa [show pushFrame sp + 0 = pushFrame sp from BitVec.add_zero _, ← BitVec.add_assoc,
      pushFrame_top] at this

/-- The saved words of the function are in this part. -/
theorem Kept.high (h : Kept m sp vm ptr len cap ra bit) (same : High sp m out) :
    Kept out sp vm ptr len cap ra bit :=
  ⟨same.1.trans h.1, (same.2 _ _ (by decide) (by decide)).trans h.2.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.2.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.2.2.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.2.2.2.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
