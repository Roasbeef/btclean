import BtcLean.Impl.ISA.RV64.GoRuntimeExists
import BtcLean.Impl.ISA.RV64.HashCalls

/-!
  # One library meets the contracts of the hash opcodes on RV64

  The theorems about btcd's hash opcodes assume contracts for library calls. If
  two of them contradicted each other, the theorems would say nothing. The model
  of the Go runtime and the contracts of the hash functions meet all of them.

  Checked claims:
  * The library meets the contracts of the hash opcodes.
  * There are permissions and an arena for which it does.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {s t : State}
  {depth fee : Nat} {digest : List UInt8}

/-- The digest that a hash function stored, as the hash opcodes read it. -/
private theorem stamp (back : Back s t) (h : Stamped p A.strict 48 20 digest s t) :
    Back s t ∧ ShaReply.argument t.mem (s.regs 2 + word 8) 20 = digest ∧
      GoSpent A.strict (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem t.mem :=
  ⟨back, h.1, ((h.2.mono fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩).weaken
      (Nat.zero_le _)).spent⟩

/-- The library serves the calls of the hash opcodes. -/
theorem digesting (u : Usable p A) (deep : 840 ≤ depth) (runs : Performs own p A.strict) :
    HashCalls p (library own p A) A.strict depth fee where
  create I start d s e type _ room := by
    have eq := plan_object (A := A) (n := 32) e.pc (by rw [type]; decide)
    obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + word 8, 8)]) u room fun _ => 0
    exact answerTake u eq room ⟨⟨rfl, rfl, rfl⟩, read, write, fresh, live, effect.spent⟩
  ripemd I start input s e small size room legal source arg _ :=
    hash_answer runs (.single (.inr (.inl e.pc)) ⟨by decide, fun pc => absurd (e.pc.symm.trans pc)
      (by decide)⟩ e.even e.frame (by omega) size room legal source deep) fun t reply => by
        have done := reply.ripemd160 e.pc
        rw [sliced, arg] at done
        exact stamp reply.back done
  sha1 I start input s e small size room legal source arg _ :=
    hash_answer runs (.single (.inr (.inr (.inl e.pc))) ⟨by decide, fun pc => absurd
      (e.pc.symm.trans pc) (by decide)⟩ e.even e.frame (by omega) size room legal source deep)
      fun t reply => by
        have done := reply.sha1 e.pc
        rw [sliced, arg] at done
        exact stamp reply.back done

/-- One library meets all contracts of the hash opcodes. -/
theorem hash_services (u : Usable p A) (deep : 840 ≤ depth) (runs : Performs own p A.strict)
    (enough : 32 ≤ fee) : HashCalls p (library own p A) A.strict depth fee ∧
      ShaCalls p (library own p A) A.strict depth fee ∧
      Hashes160 p (library own p A) A.strict depth fee ∧ CreatesHash p (library own p A) A.strict ∧
      Boxes p (library own p A) A.strict :=
  ⟨digesting u deep runs, (sha u deep runs enough).toShaCalls, hashes deep runs, creates u,
    boxes u⟩

/-- There are permissions, an arena and a library for the hash functions for which one library
meets all contracts of the hash opcodes. -/
theorem exists_hash_services (depth : Nat) (deep : 840 ≤ depth) :
    ∃ (own : Library) (p : Permissions) (A : GoBump writerAssert),
      HashCalls p (library own p A) A.strict depth 32 ∧
        ShaCalls p (library own p A) A.strict depth 32 ∧
        Hashes160 p (library own p A) A.strict depth 32 ∧ CreatesHash p (library own p A) A.strict ∧
        Boxes p (library own p A) A.strict :=
  ⟨_, access, arena, hash_services usable deep (hashing_performs usable) le_rfl⟩

end BtcLean.Impl.ISA.RV64.Runtime
