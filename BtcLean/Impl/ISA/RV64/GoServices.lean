import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.GoSlice

/-!
  # A bump allocator that meets the RV64 runtime contracts

  The proofs of findAndDelete and removeOpcodeRaw assume a runtime view and a
  library for the move and the allocation. This module builds both, so the
  assumptions are not contradictory.

  Checked claims:
  * A bump allocator over any writable arena is a runtime view.
  * One library meets the move contract and the allocation contract for it.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An arena between two addresses, with its next free address stored in one
word outside the arena. -/
structure Arena where
  /-- The address of the word that holds the next free address. -/
  slot : Word
  /-- The first address of the arena. -/
  low : Nat
  /-- The first address after the arena. -/
  high : Nat
  /-- The arena does not start at nil and does not wrap. -/
  valid : 0 < low ∧ low ≤ high ∧ high < 2 ^ 64
  /-- The word lies below the arena. -/
  below : slot.toNat + 8 ≤ low

namespace Arena

variable {A : Arena} {p : Permissions} {m : Memory} {x : Word} {cap : Nat}

/-- The next free address, kept inside the arena. -/
def top (A : Arena) (m : Memory) : Nat := max A.low (min A.high (readLE m A.slot 8).toNat)

/-- The view of the bump allocator. Everything outside the free part of the
arena is in use. -/
def runtime (A : Arena) : GoHeap where
  records x := (x - A.slot).toNat < 8
  live m x := x.toNat < A.top m ∨ A.high ≤ x.toNat
  room m := A.high - A.top m
  charge cap := cap
  floor := 2 ^ 64
  self m x h := by
    left
    have low := A.below
    have start : A.low ≤ A.top m := le_max_left _ _
    have bound := A.slot.isLt
    have place := x.isLt
    simp only [BitVec.toNat_sub] at h
    omega
  nil m := by
    left
    have start : A.low ≤ A.top m := le_max_left _ _
    exact A.valid.1.trans_le start
  view m heap same := by
    have read : readLE heap A.slot 8 = readLE m A.slot 8 := by
      refine read_kept (keep := fun x => (x - A.slot).toNat < 8) same ⟨?_, fun i hi => ?_⟩
      · have := A.below
        have := A.valid
        omega
      change (A.slot + BitVec.ofNat 64 i - A.slot).toNat < 8
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    have eq : A.top heap = A.top m := by rw [top, top, read]
    simp only [eq, and_self]

/-- The allocator returns the next free address and stores the one after the
buffer. -/
def take (A : Arena) (cap : Nat) (s : State) : State :=
  ⟨s.regs 1, fun j => if j = 10 then BitVec.ofNat 64 (A.top s.mem) else s.regs j,
    storeLE 8 s.mem A.slot (word (A.top s.mem + cap))⟩

/-- The library that serves the move and this allocator. -/
def library (A : Arena) (p : Permissions) : Library where
  ready s := MoveCall p s ∨ ∃ cap, SliceCall p cap s
  reply s t := (MoveCall p s → MoveReply s t) ∧
    ∀ cap, SliceCall p cap s → SliceReply p A.runtime cap s t

private theorem distinct {s : State} (move : MoveCall p s) (slice : SliceCall p cap s) :
    False := by
  have same := move.pc.symm.trans slice.pc
  exact absurd same (by decide)

/-- It meets the contract of the move. -/
theorem library_moves : Moves p (A.library p) where
  ready _ call := .inl call
  some s call := ⟨⟨s.regs 1, s.regs,
      LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ slice => (distinct call slice).elim⟩
  effect _ _ call reply := reply.1 call

private theorem taken {s : State} (room : cap ≤ A.high - A.top s.mem)
    (read : Span p.readable (BitVec.ofNat 64 A.low) (A.high - A.low))
    (write : Span p.writable (BitVec.ofNat 64 A.low) (A.high - A.low)) :
    SliceReply p A.runtime cap s (A.take cap s) := by
  have start : A.low ≤ A.top s.mem := le_max_left _ _
  have valid := A.valid
  have stop : A.top s.mem ≤ A.high := max_le valid.2.1 (min_le_left _ _)
  have next : A.top (A.take cap s).mem = A.top s.mem + cap := by
    have back : readLE (A.take cap s).mem A.slot 8 = word (A.top s.mem + cap) := by
      have eq := Scan.read_eight s.mem A.slot (word (A.top s.mem + cap))
      exact eq
    rw [top, back, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have place (i : Nat) (hi : i < cap) :
      (BitVec.ofNat 64 (A.top s.mem) + BitVec.ofNat 64 i).toNat = A.top s.mem + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have inner {P : Word → Prop} (h : Span P (BitVec.ofNat 64 A.low) (A.high - A.low)) :
      Span P (BitVec.ofNat 64 (A.top s.mem)) cap := by
    have part := h.field (A.top s.mem - A.low) cap (by omega)
    rwa [← BitVec.ofNat_add, Nat.add_sub_cancel' start] at part
  exact {
    pc := rfl
    stack := rfl
    thread := rfl
    read := inner read
    write := inner write
    fresh := fun i hi old => by
      change (_ < _ ∨ _ ≤ _) at old
      have eq := place i hi
      change _ < A.top s.mem ∨ A.high ≤ _ at old
      simp only [take, ↓reduceIte] at old
      rw [eq] at old
      omega
    live := fun i hi => by
      left
      rw [next]
      have eq := place i hi
      simp only [take, ↓reduceIte]
      rw [eq]
      omega
    grown := ⟨fun x h => by
        change _ < A.top s.mem ∨ _ at h
        change _ < A.top _ ∨ _
        rw [next]
        omega, by
        change A.high - A.top s.mem ≤ A.high - A.top _ + cap
        rw [next]
        omega⟩
    kept := fun x safe => ite_eq_right safe.user }

/-- It meets the contract of the allocation. -/
theorem library_allocates (read : Span p.readable (BitVec.ofNat 64 A.low) (A.high - A.low))
    (write : Span p.writable (BitVec.ofNat 64 A.low) (A.high - A.low)) :
    Allocates p (A.library p) A.runtime where
  ready _ cap call _ := .inr ⟨cap, call⟩
  some s cap call room := by
    refine ⟨A.take cap s, fun move => (distinct move call).elim, fun cap' call' => ?_⟩
    have same := congrArg BitVec.toNat (call.size.1.symm.trans call'.size.1)
    have small := call.size.2
    have small' := call'.size.2
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at same
    subst same
    exact taken room read write
  effect _ _ cap call reply := reply.2 cap call

end Arena

end BtcLean.Impl.ISA.RV64
