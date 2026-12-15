import SailTrace
import BtcLean.Impl.ISA.RV64.VerifySequencePoolService

/-!
  # External service edges of the concrete RV64 sequence verifier

  Allocation and delete stop at the pinned C++ entries. Both library
  calls go through the actual stubs to their resolved addresses. These
  four services are the only places where a client trace may take a
  deterministic response instead of a paired instruction.

  Checked claims:
  * Every service starts at an aligned PC.
  * Every response preserves all executable bytes. This includes
    the allocator's private index write and the library copies.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536


open VerifySequencePool (Images permissions respond)

/-- The original service supplies a result at an allocator, sized
delete, bounded fill or authorized bulk-copy request. -/
def External (s t : State) : Prop :=
  respond s = some t ∧
  (s.pc = coreRV64OperatorNewBase ∨ s.pc = coreRV64SizedDeleteBase ∨
    Memset.Request permissions VerifyWitness.fill s ∨
    ∃ live n, Memmove.Request permissions live 0x5300 n s)

variable {s t : State}

/-- These four linked or resolved service addresses are aligned. -/
theorem External.even (service : External s t) : s.pc.toNat % 2 = 0 := by
  rcases service.2 with pc | pc | ⟨pc, _⟩ | ⟨_, _, pc, _⟩ <;> rw [pc] <;> decide

private theorem outside {a x : Word} {n : Nat}
    (write : Span permissions.writable a n) (text : permissions.executable x) :
    ¬ (x - a).toNat < n := by
  intro hit
  have written := write.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at written
  exact permissions.protectedCode x text written

open VerifySequencePool (tag give move allocation atNew atDelete)

private theorem kept {s : State} {ptr : Word} {next : Nat} :
    Tokenizer.Keeps permissions.executable s.mem (give s ptr next).mem := by
  intro x text
  have bound := text.2.1
  have away : ¬(x - tag).toNat < 8 := by
    rw [BitVec.toNat_sub, show tag.toNat = 0x90000000 by decide]
    omega
  exact ite_eq_right away

/-- The allocator writes at most the hidden counter, and a service
writing guest memory can only affect writable data. -/
theorem External.keeps (service : External s t) :
    Tokenizer.Keeps permissions.executable s.mem t.mem := by
  obtain ⟨reply, request⟩ := service
  rcases request with pc | pc | fill | ⟨live, n, moveReq⟩
  · rw [atNew pc, allocation] at reply
    split_ifs at reply <;> cases reply
    · exact fun _ _ => rfl
    · exact kept
    · exact kept
    exact fun _ _ => rfl
  · rw [atDelete pc] at reply
    cases reply
    exact fun _ _ => rfl
  · obtain ⟨pc, _, _, zero, size, _, write, _⟩ := fill
    rw [respond, pc, ite_eq_right (by decide), ite_eq_left ⟨rfl, zero, Or.inl size⟩,
      size] at reply
    cases reply
    exact fun _ ex => ite_eq_right (outside write ex)
  obtain ⟨pc, _, _, _, _, bound, arg, _, _, write, _⟩ := moveReq
  rw [respond, ite_eq_left pc] at reply
  cases reply
  intro x ex
  dsimp only [move]
  rw [arg, Tokenizer.word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_right (outside write ex)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.External.keeps

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
