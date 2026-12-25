import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # Replies of a library function for a concrete allocator on x86-64

  To show that a contract can be met, one needs a reply to each admitted
  call. These replies return to the caller with a chosen result and a chosen
  final memory.

  Checked claims:
  * `back`: such a reply is a return as the calling convention asks for.
  * `moved_changes`, `moved_read`: the memory after a copy.
-/

namespace BtcLean.Impl.ISA.X86.SlotReply

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)

variable {s : State}

/-- One reply for a given result and final memory. It changes no register
but RAX and the stack pointer. -/
def respond (s : State) (a : Word) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then a
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

/-- This is a return to the caller. -/
theorem back (a : Word) (m : Memory) : Back s (respond s a m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The memory after a copy of `n` bytes. -/
def moved (m : Memory) (dst src : Word) (n : Nat) : Memory :=
  fun x => if (x - dst).toNat < n then m (src + (x - dst)) else m x

/-- Only the target of the copy changes. -/
theorem moved_changes {m : Memory} {dst src : Word} {n : Nat} (rs : List (Word × Nat)) :
    Changes ((dst, n) :: rs) m (moved m dst src n) := fun _ gap =>
  ite_eq_right (not_lt.mpr (gap (dst, n) List.mem_cons_self))

/-- The target holds the old bytes of the source. -/
theorem moved_read {m : Memory} {dst src : Word} {n i : Nat} (wide : i < 2 ^ 64) (lt : i < n) :
    moved m dst src n (dst + word i) = m (src + word i) := by
  have at_ : dst + word i - dst = word i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value : (word i).toNat = i := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [moved, at_, value, ite_eq_left lt]

end BtcLean.Impl.ISA.X86.SlotReply
