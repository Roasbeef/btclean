import BtcLean.Impl.ISA.X86.HashJoined
import BtcLean.Impl.ISA.X86.HashLibrary
import BtcLean.Impl.ISA.X86.LoopGuarded

/-!
  # The replies of btcd's hash functions exist on x86-64

  The split library asks for a reply of the linked code at every legal call of a hash function.
  This module shows that the specifications of the hashes give one, so no contract asks for a
  reply that does not exist.

  Checked claims:
  * For the bump allocator, every legal call of a hash function has a legal reply.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {H : GoHeap} {I : Word → Prop}
  {start m : Memory} {s : State} {depth top n k : Nat} {g : Word} {digest : List UInt8}

private theorem other {P : Prop} {a b : Word} (pc : s.pc = a) (ne : a ≠ b) : s.pc = b → P :=
  fun same => absurd (pc.symm.trans same) ne

/-- An allocation writes only the arena and the records. -/
theorem tame_take (u : Usable p A) (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8) :
    Tame p (A.heap.guarded writerAssert p) m (A.take m n f) := by
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at room
  have stop := A.stop
  have top : (A.top m).toNat = A.low + 8 * A.used m ∨ n = 0 := by
    have low : A.used m ≤ A.size := min_le_left _ _
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    omega
  intro x no off
  rw [GoBump.take, ite_eq_right fun inside => no (u.2 x ?_ ?_).2, GoBump.settle_off off]
  all_goals
    have := x.isLt
    rw [BitVec.toNat_sub] at inside
    omega

/-- The digest is in the argument slots, and only these changed. -/
private theorem stamped (f : GoFrame p H ⟨s.regs 4, depth, top⟩ g I start s.mem)
    (size : digest.length = n) (low : n ≤ k) (fits : 8 + k ≤ top) (small : n < 2 ^ 64) :
    Stamped p H k n digest s (digested s digest) := by
  refine ⟨writeList_argument size small, (GoEffect.changes (rs := [(s.regs 4 + 8, n)])
    (size ▸ writeList_changes) fun x mine r one => ?_).mono fun r one => ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact f.held.off_high (off := 8) (f.held.records x mine) (by dsimp only; omega)
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- Every legal call of a hash function has a reply. -/
theorem hash_replies (u : Usable p A) : Hashed p (A.heap.guarded writerAssert p) := by
  intro s ask
  cases ask with
  | write enter sink fits size room legal source clear deep =>
    have frame := ShaStream.write_frame s.mem (s.regs 0) (s.regs 3) (s.regs 1)
    have writes : Changes [(s.regs 0, 120)] s.mem _ := .framed frame (.head _)
    refine ⟨ret s (s.regs 1) 0 0 (ShaStream.write s.mem (s.regs 0) (s.regs 3) (s.regs 1)),
      ⟨rfl, rfl, rfl, enter.run.low, enter.run.high⟩, ⟨rfl, rfl⟩,
      Changes.tame writes fun r one => ?_,
      fun _ => ⟨⟨rfl, rfl⟩, fun msg at_ few =>
          at_.write (by simp [sliced, ShaReply.argument]; omega) rfl,
        sink.toGoOwned.own (.head _) (.framed frame (.head _))⟩, other enter.run.pc (by decide),
      other enter.run.pc (by decide), other enter.run.pc (by decide),
      other enter.run.pc (by decide), other enter.run.pc (by decide)⟩
    obtain rfl := List.mem_singleton.mp one
    exact sink.write
  | sum enter sink fits nil room deep =>
    obtain ⟨-, read, write, free, live, bytes, effect⟩ := A.take_spec (C := writerAssert)
      (p := p) (m := s.mem) (n := 32) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 32)]) u.1 u.2
      (room.trans GoHeap.guarded_le) fun i => (ShaStream.finish s.mem (s.regs 0))[i]!.toBitVec
    refine ⟨ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun i =>
      (ShaStream.finish s.mem (s.regs 0))[i]!.toBitVec),
      ⟨rfl, rfl, rfl, enter.run.low, enter.run.high⟩, ⟨rfl, rfl⟩, ?_,
      other enter.run.pc (by decide), fun _ => ⟨rfl, by
        change 32 ≤ (32 : Word).toNat ∧ (32 : Word).toNat < 2 ^ 63
        decide, read, free, live, ?_, effect.guarded⟩,
      other enter.run.pc (by decide), other enter.run.pc (by decide),
      other enter.run.pc (by decide), other enter.run.pc (by decide)⟩
    · exact tame_take u (n := 32) (room.trans GoHeap.guarded_le) fun i =>
        (ShaStream.finish s.mem (s.regs 0))[i]!.toBitVec
    refine (ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_).trans sink.stream.finish.symm
    refine (bytes j (by rwa [Sha256.sha256_length] at hj)).trans ?_
    rw [sink.stream.finish, getElem!_pos _ j hj]
  | single entry slots zero canonical frame fits size room legal source deep =>
    have still {digest : List UInt8} {n : Nat} (size : digest.length = n) (low : n ≤ 48) :
        Tame p (A.heap.guarded writerAssert p) s.mem (digested s digest).mem := by
      refine Changes.tame (rs := [(s.regs 4 + 8, n)]) (size ▸ writeList_changes) fun r one => ?_
      obtain rfl := List.mem_singleton.mp one
      exact frame.held.high (off := 8) frame.held.write (by dsimp only; omega)
    have back {digest : List UInt8} : Back s (digested s digest) :=
      ⟨rfl, rfl, rfl, zero.1, zero.2⟩
    rcases entry with pc | pc | pc | pc
    · exact ⟨digested s (Sha256.sha256 (sliced s 0 3)), back, ⟨rfl, rfl⟩,
        still (Sha256.sha256_length _) (by decide), other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Sha256.sha256_length _) (by decide) (slots.2 pc) (by decide),
        other pc (by decide), other pc (by decide), other pc (by decide)⟩
    · exact ⟨digested s (Ripemd160.ripemd160 (sliced s 0 3)), back, ⟨rfl, rfl⟩,
        still (Ripemd160.ripemd160_length _) (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Ripemd160.ripemd160_length _) (by decide) slots.1 (by decide),
        other pc (by decide), other pc (by decide)⟩
    · exact ⟨digested s (Sha1.sha1 (sliced s 0 3)), back, ⟨rfl, rfl⟩,
        still (Sha1.sha1_length _) (by decide), other pc (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Sha1.sha1_length _) (by decide) slots.1 (by decide),
        other pc (by decide)⟩
    · exact ⟨digested s (Hash160.hash160 (sliced s 0 3)), back, ⟨rfl, rfl⟩,
        still (Hash160.hash160_length _) (by decide), other pc (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Hash160.hash160_length _) (by decide) slots.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.Services
