import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.SecpCall
import BtcLean.Impl.ISA.X86.XOnlyLibrary

/-!
  # A call of the x86-64 XOnlyPubKey functions

  The caller shows what the function needs and continues from any admitted
  result. The stack of the function lies below the caller's frame.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)
open CoreSha (Back)

/-- The return link and the stack of a call, as an offset range from the
stack pointer. -/
abbrev low : Word × Nat := (18446744073709502456#64, 49160)

/-- The stack block of a routine with a frame of `n` bytes. -/
abbrev zone (n : Nat) : Word × Nat := (low.1, low.2 + n)

/-- The stack of a routine with a frame of `n` bytes. The `above` bytes
over the frame are only read. -/
abbrev Room (p : Permissions) (sp : Word) (n above : Nat) : Prop := StackRoom p low.2 n above sp

variable {p : Permissions} {lib : Library} {encode : Point → Vector UInt8 64} {u : State}
  {post : State → Prop} {k : Service} {sp a fs back pc : Word} {n size above : Nat}
  {g : Nat → Word} {m : Memory}

/-- The bottom of the block. -/
theorem low_eq (sp : Word) : sp - BitVec.ofNat 64 low.2 = sp + low.1 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- The block above a released part of the frame. -/
theorem release (h : Room p sp n above) {k : Nat} (le : k ≤ n) (even : k % 16 = 0) :
    Room p (sp + BitVec.ofNat 64 k) (n - k) above := by
  have cut {ok : Word → Prop} {a b : Nat} (s : UserSpan ok (sp - BitVec.ofNat 64 low.2) a)
      (fit : k + b ≤ a) : UserSpan ok (sp + BitVec.ofNat 64 k - BitVec.ofNat 64 low.2) b := by
    have := s.field k b fit
    rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-_), ← BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg] at this
  refine ⟨?_, cut h.read (by omega), cut h.write (by omega)⟩
  have := h.aligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The caller continues from every result. -/
theorem serve (cover : lib.Covers (library p encode)) (entry : SysVEntry p secpStack u)
    (linked : Linked p u.mem) (pc : u.pc = k.base) (needs : k.needs p encode u)
    (next : ∀ v, Back u v → Changes (k.writes u) u.mem v.mem → k.effect encode u v →
      Served p lib post v) : Served p lib post u :=
  .cover cover ⟨k, pc, linked, entry, needs⟩ fun v reply =>
    next v reply.1 (reply.2 k pc).1 (reply.2 k pc).2

/-- A call instruction meets the entry conditions. -/
theorem entry (call : Calling sp fs g m pc back u) (room : Room p sp size above)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) : SysVEntry p secpStack u := by
  have bottom : sp - 8 - BitVec.ofNat 64 secpStack = sp + low.1 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  refine call.entry df room.aligned user ?_ ?_
  · rw [bottom]
    exact room.load _ _ (by
      change (low.1 + BitVec.ofNat 64 low.2).toNat + low.2 ≤ low.2 + size + above
      rw [show (low.1 + BitVec.ofNat 64 low.2).toNat = 0 from by decide]
      omega)
  · rw [bottom]
    exact room.store _ _ (by
      change (low.1 + BitVec.ofNat 64 low.2).toNat + low.2 ≤ low.2 + size
      rw [show (low.1 + BitVec.ofNat 64 low.2).toNat = 0 from by decide]
      omega)

/-- A range apart from the stack of the call. -/
theorem below (call : Calling sp fs g m pc back u)
    (gap : DisjointRead (sp + low.1) low.2 a n) : ClearOfCall u a n := by
  have bottom : sp - 8 - BitVec.ofNat 64 secpStack = sp + low.1 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  rw [ClearOfCall, call.top, bottom]
  exact gap

end BtcLean.Impl.ISA.X86.XOnly
