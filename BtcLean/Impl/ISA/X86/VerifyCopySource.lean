import BtcLean.Impl.ISA.X86.VerifyCopyInstall
import BtcLean.Impl.ISA.X86.VerifyRelease
import BtcLean.Impl.ISA.X86.EvalSerialize

/-!
  # Live memory during the P2SH copy on x86-64

  After the first interpreter returns, the verifier's two allocation
  requests use the same link slot. Their callees may reuse the
  retired interpreter frame below it. Neither allocation may occupy
  that frame or overwrite the original element.

  Checked claims:
  * The live set includes the original element and its single byte.
  * A response preserves every live read outside the retired stack.
  * The saved size and source end survive both responses.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.Numeric (owned own)

/-- The two interpreter allocations remain owned while making a copy. -/
def sourceLive (live : Word → Prop) (buf src : Word) : Word → Prop :=
  withElement (owned live buf) src

/-- The second request also protects the new destination header. -/
def vectorLive (live : Word → Prop) (buf src dst : Word) : Word → Prop :=
  withElement (sourceLive live buf src) dst

/-- The allocator may use the retired frame below its incoming link. -/
def betweenCalls (live : Word → Prop) (sp x : Word) : Prop :=
  live x ∧ 1864 ≤ (x - sp).toNat

/-- The verifier's writable frame, live executable images and the
two allocations that hold the original single-byte item. -/
structure CopyResources (p : Permissions) (live : Word → Prop) (base sp buf src : Word) : Prop where
  /-- The caller can read its slots and the common allocator link. -/
  read : UserSpan p.readable sp 2632
  /-- The caller can write its slots and the common allocator link. -/
  write : UserSpan p.writable sp 2632
  /-- The allocator receives a SysV stack. -/
  aligned : (sp + 1864#64).toNat % 16 = 8
  /-- The entire stack area remains unavailable for heap allocation. -/
  frame : Span live sp 2632
  /-- The verifier can fetch each reached block. -/
  ex : UserSpan p.executable base verdictCode.size
  /-- The verifier's code remains live across both calls. -/
  body : Span live base verdictCode.size
  /-- The allocator is executable at the relative target of both calls. -/
  entry : UserSpan p.executable (base + 0x2cf370) coreAMD64OperatorNew.size
  /-- The allocator image survives the first response. -/
  alloc : Span live (base + 0x2cf370) coreAMD64OperatorNew.size
  /-- The first interpreter owns the source byte. -/
  byte : Number.Allocation live p buf
  /-- The source element is separate from its byte and the caller. -/
  item : StackMove.Allocation (owned live buf) p src

variable {p : Permissions} {live outer : Word → Prop} {m out : Memory}
  {base sp buf src dst a : Word} {k : Nat} {s t : State}

/-- Every byte of the newly allocated header belongs to its extended live set. -/
theorem elementSpan (item : StackMove.Allocation outer p src) :
    Span (withElement live src) src 24 := by
  refine ⟨item.1.2.1.1, fun i hi => .inr ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- Any original live subrange stays live while the source is protected. -/
theorem sourceSpan (held : Span live a k) : Span (sourceLive live buf src) a k :=
  held.mono (fun _ h => .inl (.inl h))

/-- The original payload byte is protected by the source live set. -/
theorem payloadSpan (live : Word → Prop) (buf src : Word) :
    Span (sourceLive live buf src) buf 1 :=
  (own live buf).mono (fun _ h => .inl h)

/-- An allocator response preserves caller reads outside the retired
stack and the word available for the next link. -/
theorem afterCopyCall (back : GetOp.Resumes (betweenCalls live sp) s t) :
    Heap.Preserved live sp 1872 s.mem t.mem :=
  fun a n h away => back.2.2.2.2.read
    ⟨h.1, fun i hi => ⟨h.2 i hi, le_trans (by decide : 1864 ≤ 1872) (away i hi)⟩⟩

/-- All live caller slots between the allocator link and the end of
the frame retain their values under this preservation relation. -/
theorem copySlot {off : Word} (frame : Span live sp 2632)
    (keep : Heap.Preserved live sp 1872 m out)
    (lo : 1872 ≤ off.toNat) (hi : off.toNat + k ≤ 2632) :
    readLE out (sp + off) k = readLE m (sp + off) k := by
  apply keep
  · simpa using frame.field off.toNat k hi
  · intro i h
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega

/-- Executable code cannot overlap the writable stack frame. -/
theorem CopyResources.safe (env : CopyResources p live base sp buf src)
    (ex : UserSpan p.executable a k) : DisjointRead sp 2632 a k := by
  intro i hi
  by_contra! bad
  have write := (env.write.2 _ bad).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm sp,
    BitVec.sub_add_cancel] at write
  exact p.protectedCode _ (ex.2 i hi).2 write

/-- The mapped entry at the relative target is in canonical user space. -/
theorem CopyResources.target (env : CopyResources p live base sp buf src) :
    (base + 0x2cf370).toNat < 2 ^ 47 := by
  have nonempty : 0 < coreAMD64OperatorNew.size := by decide +kernel
  have user := (env.entry.2 0 nonempty).1
  rw [BitVec.add_zero] at user
  exact user

end BtcLean.Impl.ISA.X86.Verify
