import BtcLean.Impl.ISA.GoEffect

/-!
  # Memory that goroutines share

  Some objects belong to several goroutines at once, such as a lock and the map
  behind it. Another goroutine may change them at any time, so no routine
  relies on their contents. A write to such an object is therefore no change
  that a caller has to know about. This module states that as a property of
  the range: every write to it is an effect without listed changes.

  Checked claims:
  * A part of a shared range is shared, and a routine may rely on none of it.
  * A range is shared if it holds no record of the runtime and if the view of
    the heap never counts it among the bytes that a routine may rely on.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- No routine relies on these `n` bytes. A write to them is an effect of Go
code that lists no change. -/
def Shared (p : Permissions) (C : GoAssert) (H : GoHeap) (a : Word) (n : Nat) : Prop :=
  ∀ (sp : Word) (m heap : Memory), Changes [(a, n)] m heap → GoEffect p C H sp [] 0 m heap

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : Word} {n k : Nat}

/-- A part of a shared range is shared. -/
theorem Shared.part (h : Shared p C H a n) (off : Nat) (fits : off + k ≤ n) :
    Shared p C H (a + word off) k := fun sp m heap writes => h sp m heap fun x out => by
  refine writes x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact Inside.outside (r := (a + word off, k)) (q := (a, n)) ⟨off, rfl, fits⟩
    (out _ (List.mem_singleton_self _))

/-- A routine may not rely on a shared byte. -/
theorem Shared.free (h : Shared p C H a n) {sp : Word} {m : Memory} {i : Nat} (lt : i < n) :
    ¬H.Safe sp m (a + word i) := fun safe => by
  have writes : Changes [(a, n)] m
      (fun y => if y = a + word i then m (a + word i) + 1 else m y) := fun y out => by
    refine ite_eq_right ?_
    rintro rfl
    have far := out _ (List.mem_singleton_self _)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat] at far
    have := Nat.mod_le i (2 ^ 64)
    dsimp only at far
    omega
  have same := (h sp m _ writes).kept _ safe nofun
  rw [ite_eq_left rfl] at same
  revert same
  generalize m (a + word i) = b
  revert b
  decide

/-- Bytes that are neither records nor in use for the view of the heap are
shared. -/
theorem Shared.loose (records : ∀ x, H.records x → n ≤ (x - a).toNat)
    (live : ∀ (m : Memory) (x : Word), H.live m x → n ≤ (x - a).toNat) : Shared p C H a n :=
  fun _ m _ writes => .plain
    (fun x mine => writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact records x mine)
    fun x safe _ => writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact live m x safe.live

end BtcLean.Impl.ISA
