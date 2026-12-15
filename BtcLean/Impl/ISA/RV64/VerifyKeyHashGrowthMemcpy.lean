import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterMalloc

/-!
  # The RV64 signature header copy call

  Once malloc succeeds the header still resides in the inline object.
  The biased count is saved before calling the linked copy stub.

  Checked claims:
  * The copy receives the old one to three bytes and the fresh pointer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap : Nat}

/-- The helper copies only the old header, saving the new capacity,
the biased size and the buffer address across the library call. -/
def AtMemcpy (r : Nat → Word) (m : Memory) (width cap : Nat) (s : State) : Prop :=
  s.pc = coreRV64MemcpyPLTBase ∧ s.regs 1 = coreRV64PrevectorChangeBase + 134 ∧
  s.regs 10 = signatureBuffer ∧ s.regs 11 = pushObject ∧ s.regs 12 = word width ∧
  s.regs 9 = word cap ∧ s.regs 18 = word (width + 29) ∧ s.regs 20 = signatureBuffer ∧
  GrowthLive r s.regs ∧ s.mem = m

/-- The allocated buffer passes the null test. The linked call
requests exactly the old header and biases its count by 29. -/
theorem callMemcpy
    (mapped : Text.Mapped coreRV64PrevectorChangeBase coreRV64PrevectorChange m)
    (ex : TextAccess permissions coreRV64PrevectorChangeBase coreRV64PrevectorChange.size)
    (kept : GrowthLive r q) (ptr : q 10 = signatureBuffer)
    (capacity : q 9 = word cap) (count : q 18 = word width) (few : width ≤ 3) :
    CheckedArrives permissions ⟨coreRV64PrevectorChangeBase + 112, q, m⟩
      (AtMemcpy r m width cap) := by
  rv_window mapped ex
  rw [ptr, ite_eq_right (by decide)]
  rv_window mapped ex
  have bias := Spend.signatureBiased (by omega : width ≤ 523)
  rw [count, headerWord few, bias.1, bias.2.2]
  refine ⟨_, .refl, rfl, rfl, ptr, kept.2.1, rfl, capacity, rfl, rfl, kept.after ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
