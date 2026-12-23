import BtcLean.Impl.ISA.RV64.EngineWitnessFlagShaReply
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeySha

/-!
  # The RV64 SHA-256 reply on the empty key

  The cryptographic service computes from the reached registers
  and input memory. Its lower stack contents are arbitrary.

  Checked claims:
  * The reply returns SHA-256 of the selected key to Hash160.
  * The saved input, output pointer and two earlier stack slots survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature : Script.Token} {op : UInt8} {m : Memory} {s u : State}

/-- Every allowed scratch memory yields the digest of the selected
key and restores the caller's links and live engine fields. -/
theorem ReachedZeroKeySha.serve (run : ReachedZeroKeySha m sig hash signature op s u)
    (scratch : Memory) :
    ∃ back, zeroKeyShaReply scratch u = some back ∧ AfterSha m sig signature ⟨op, []⟩ u back := by
  obtain ⟨back, reply, ret⟩ := run.request.serve scratch
  obtain ⟨_, _, _, _, _, call⟩ := run.path
  have frame : Scan.Framed u.mem back.mem 0x7000 (shaScratch + 64) := by
    intro a n gap
    apply ret.keep (fun j hj => le_trans (Nat.le_add_right _ 64) (gap j hj))
    rw [run.request.stack]
    exact gap.storeField (shaScratch + 8) 56 (by omega)
  have answer : ShaAnswer ⟨op, []⟩ u back := by
    obtain ⟨pc, stack, thread, _⟩ := ret.abi
    refine ⟨ret, pc.trans call.link, stack.trans call.stack, thread.trans call.thread,
      frame, ?_, ?_⟩
    · rw [stack]
      apply Eq.trans _ call.outer
      apply ret.keep <;> rw [call.stack] <;> exact separate (by decide) (by decide) (by decide)
    intro j hj
    have bound : ([] : List UInt8).length < 2 ^ 64 := by decide
    rw [stack]
    exact (ret.output j (hj.trans_le (Sha256.sha256_length []).le)).trans
      (ShaReply.digest (bytes := []) call.len bound
        (fun i hi => False.elim (Nat.not_lt_zero i hi)) j hj)
  have kept := run.data.afterStack (by decide) (by decide) answer.effect
  have same (a : Word) (gap : 0x7000 + (shaScratch + 64) ≤ a.toNat) (fit : a.toNat + 8 ≤ 2^64) :=
    answer.effect _ _ (separate (by decide) fit (.inl gap))
  have area : DisjointRead 0x7000 (shaScratch + 64) (hashBase old + 144) 20 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨back, reply, answer, kept, (same _ (by decide) (by decide)).trans call.spill,
    (same _ (by decide) (by decide)).trans call.result,
    fun j hj => (answer.effect.byte area hj).trans (call.cleared j hj)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
