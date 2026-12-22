import BtcLean.Impl.ISA.X86.EngineWitnessFlagSha

/-!
  # The x86-64 SHA-256 reply on the flagged path

  The service reads the reached input slice and writes its result
  above the pushed link. Its private stack contents are arbitrary.

  Checked claims:
  * After OP_0, SHA consumes the exact second push for every scratch image.
  * The reply returns SHA-256 of the selected key to Hash160.
  * The caller's links, zeroed result and original slots survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s u : State}

private theorem resumed (a : State) (heap : Memory) : (resume a 0xdead heap).mem = heap := rfl

/-- The second push supplies all key bytes to SHA for either
initial signature and any service scratch. -/
theorem ReachedSha.serveInitial
    (run : ReachedSha m sig hash signature key s u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (seq : InitialPushSequence sig [signature, key]) (scratch : Memory) :
    ∃ back, shaReply scratch u = some back ∧ AfterSha m sig signature key u back := by
  obtain ⟨_, _, _, _, _, call⟩ := run.path
  obtain ⟨pos, bound⟩ := seq.keyBounds
  have reply : shaReply scratch u = some (resume u 0xdead (shaEffect scratch u)) := by
    apply ite_eq_left
    exact ⟨call.pc, call.link, run.length.symm ▸ pos, run.length.symm ▸ bound⟩
  have abi := call.abi scratch
  have mem := resumed u (shaEffect scratch u)
  generalize resume u 0xdead (shaEffect scratch u) = back at reply abi mem
  have answer : ShaAnswer key u back := by
    refine ⟨abi, abi.1.trans call.link, ?_, ?_, ?_, ?_⟩
    · rw [abi.2.1, call.top, BitVec.add_assoc]
      rfl
    · rw [mem]
      exact call.effect scratch
    · rw [mem]
      exact call.arguments scratch
    rw [mem, abi.2.1]
    intro j hj
    have gap : DisjointRead 0x7000 (shaScratch (hashFrame + 160)) (u.regs 4 + 8) 32 := by
      rw [call.top]
      exact separate (by decide) (by decide) (by decide)
    have fit := hj.trans_le (Sha256.sha256_length key.data).le
    exact (call.outside.byte gap fit).trans
      (shaResult_digest _ _ call.len (by omega) run.input j hj)
  have kept := run.data.afterStack src (by decide) (by decide) answer.effect
  obtain ⟨_, _, bp, thread, tls, lo, hi, _⟩ := answer.abi
  have same (a : Word) (lower : 0x7000 + (shaScratch (hashFrame + 160) + 64) ≤ a.toNat)
      (fit : a.toNat + 8 ≤ 2^64) :=
    answer.effect a 8 (separate (by decide) fit (.inl lower))
  have gap : DisjointRead 0x7000 (shaScratch (hashFrame + 160) + 64) (hashFrame + 296) 20 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨back, reply, answer, kept, bp.trans call.base, thread.trans call.thread.1,
    tls.trans call.thread.2, lo.trans call.zero.1, hi.trans call.zero.2,
    (same _ (by decide) (by decide)).trans call.saved,
    (same _ (by decide) (by decide)).trans call.outer,
    (same _ (by decide) (by decide)).trans call.spill,
    (same _ (by decide) (by decide)).trans call.result,
    fun j hj => (answer.effect.byte gap hj).trans (call.cleared j hj)⟩

/-- Every allowed scratch memory yields the digest of the selected
key and restores the caller's links and live engine fields. -/
theorem ReachedSha.serve (run : ReachedSha m sig hash signature key s u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (seq : PushSequence sig [signature, key]) (scratch : Memory) :
    ∃ back, shaReply scratch u = some back ∧ AfterSha m sig signature key u back := by
  exact ReachedSha.serveInitial run src (.inl seq) scratch

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
