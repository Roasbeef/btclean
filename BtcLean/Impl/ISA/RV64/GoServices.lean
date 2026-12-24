import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.GoSlice

/-!
  # One RV64 library for the byte move and the slice allocation

  The proofs of findAndDelete and removeOpcodeRaw assume a library that
  serves both runtime calls. This module gives such a library.

  Checked claims:
  * One library meets the move contract and, for every call site and every
    capacity with a free buffer, the allocation contract.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {own keep : Word → Prop} {link a : Word} {cap : Nat}

/-- The library that serves the move and all allocations of valid size. -/
def goLibrary (p : Permissions) (own keep : Word → Prop) : Library where
  ready s := MoveCall p s ∨ ∃ link cap, cap < 2 ^ 63 ∧ SliceCall p link cap s
  reply s t := (MoveCall p s → MoveReply s t) ∧
    ∀ link cap, cap < 2 ^ 63 → SliceCall p link cap s → SliceReply p own keep cap s t

private theorem distinct {s : State} (move : MoveCall p s) (slice : SliceCall p link cap s) :
    False := by
  have same := move.pc.symm.trans slice.pc
  exact absurd same (by decide)

/-- It meets the contract of the move. -/
theorem goLibrary_moves : Moves p (goLibrary p own keep) where
  ready _ call := .inl call
  some s call := ⟨⟨s.regs 1, s.regs,
      LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ slice => (distinct call slice).elim⟩
  effect _ _ call reply := reply.1 call

/-- It meets the contract of an allocation if some buffer is free. -/
theorem goLibrary_allocates (small : cap < 2 ^ 63) (read : Span p.readable a cap)
    (write : Span p.writable a cap) (fresh : ∀ i, i < cap → ¬own (a + BitVec.ofNat 64 i)) :
    Allocates p (goLibrary p own keep) own keep link cap where
  ready _ call := .inr ⟨link, cap, small, call⟩
  some s call := by
    refine ⟨⟨s.regs 1, fun j => if j = 10 then a else s.regs j, s.mem⟩,
      fun move => (distinct move call).elim, fun link' cap' small' call' => ?_⟩
    have same := congrArg BitVec.toNat (call.size.symm.trans call'.size)
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at same
    subst same
    exact ⟨rfl, rfl, rfl, read, write, fresh, fun _ _ => rfl⟩
  effect _ _ call reply := reply.2 _ _ small call

end BtcLean.Impl.ISA.RV64
