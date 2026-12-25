import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.XOnlyLibrary
import BtcLean.Impl.ISA.StackBlock

/-!
  # A secp256k1 call from RV64 code

  The caller shows what the function needs and continues from any admitted
  result. The stack of the function lies below the caller's frame.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word State DisjointRead)
open BtcLean.Secp256k1 (Point)
open CoreSha (Back)

/-- The stack of a call, as an offset range from the stack pointer. -/
abbrev low : Word × Nat := (18446744073709502464#64, 49152)

/-- The stack block of a routine with a frame of `n` bytes. -/
abbrev zone (n : Nat) : Word × Nat := (low.1, low.2 + n)

/-- The stack that a routine with a frame of `n` bytes needs. -/
structure Room (p : Permissions) (sp : Word) (n : Nat) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole block is readable. -/
  read : Span p.readable (sp + low.1) (low.2 + n)
  /-- The whole block is writable. -/
  write : Span p.writable (sp + low.1) (low.2 + n)

variable {p : Permissions} {lib : Library} {encode : Point → Vector UInt8 64} {u : State}
  {post : State → Prop} {k : Service} {sp a o : Word} {n size : Nat}

/-- The stack below the stack pointer starts at the bottom of the block. -/
theorem low_eq (sp : Word) : sp - BitVec.ofNat 64 depth = sp + low.1 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- A range of the block is writable. -/
theorem Room.store (h : Room p sp size) (o : Word) (n : Nat)
    (fit : (o - low.1).toNat + n ≤ low.2 + size) : Span p.writable (sp + o) n := by
  have := h.write.field (o - low.1).toNat n fit
  rwa [StackBlock.rebase (zone size)] at this

/-- A range of the block is readable. -/
theorem Room.load (h : Room p sp size) (o : Word) (n : Nat)
    (fit : (o - low.1).toNat + n ≤ low.2 + size) : Span p.readable (sp + o) n := by
  have := h.read.field (o - low.1).toNat n fit
  rwa [StackBlock.rebase (zone size)] at this

/-- The block above a released frame. -/
theorem Room.release (h : Room p sp n) {k : Nat} (le : k ≤ n) (even : k % 16 = 0) :
    Room p (sp + BitVec.ofNat 64 k) (n - k) := by
  have cut {ok : Word → Prop} (s : Span ok (sp + low.1) (low.2 + n)) :
      Span ok (sp + BitVec.ofNat 64 k + low.1) (low.2 + (n - k)) := by
    have := s.field k (low.2 + (n - k)) (by omega)
    rwa [BitVec.add_assoc, BitVec.add_comm low.1, ← BitVec.add_assoc] at this
  refine ⟨?_, cut h.read, cut h.write⟩
  have := h.aligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The caller continues from every result. -/
theorem serve (cover : lib.Covers (library p encode)) (room : Room p sp n)
    (linked : Linked p u.mem) (pc : u.pc = k.base) (top : u.regs 2 = sp)
    (link : (u.regs 1).toNat % 2 = 0) (needs : k.needs p encode u)
    (next : ∀ v, Back u v → Changes (k.writes u) u.mem v.mem → k.effect encode u v →
      Served p lib post v) : Served p lib post u := by
  have entry : Entry p u k := by
    refine ⟨pc, linked, top ▸ room.aligned, link, ?_⟩
    rw [top, low_eq]
    have cut {ok : Word → Prop} (h : Span ok (sp + low.1) (low.2 + n)) :
        Span ok (sp + low.1) depth :=
      ⟨(Nat.add_le_add_left (Nat.le_add_right depth n) _).trans h.1,
        fun i lt => h.2 i (Nat.lt_add_right n lt)⟩
    exact ⟨cut room.read, cut room.write⟩
  exact .cover cover ⟨k, entry, needs⟩ fun v reply =>
    next v reply.1 (reply.2 k pc).1 (reply.2 k pc).2

/-- A range apart from the stack of the call. -/
theorem below (top : u.regs 2 = sp) (gap : DisjointRead (sp + low.1) low.2 a n) :
    Below u a n := by
  unfold Below
  rwa [top, low_eq]

end BtcLean.Impl.ISA.RV64.XOnly
