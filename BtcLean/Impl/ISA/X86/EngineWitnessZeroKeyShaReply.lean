import BtcLean.Impl.ISA.X86.EngineWitnessFlagShaReply
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyShaService

/-!
  # The SHA result for the empty x86-64 key

  Checked claims:
  * The service writes the empty input digest and the three original
    slice words, retaining both earlier items and the caller's links.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {s u : State}

private theorem resumed (a : State) (heap : Memory) : (resume a 0xdead heap).mem = heap := rfl

/-- The empty service returns the actual digest bytes, spill slots,
registers and frame needed by the measured HASH160 continuation. -/
theorem ReachedSha.serveZeroKey
    (run : ReachedSha m sig hash signature ⟨op, []⟩ s u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (scratch : Memory) :
    ∃ back, zeroKeyShaReply scratch u = some back ∧
      AfterSha m sig signature ⟨op, []⟩ u back := by
  obtain ⟨_, _, _, _, _, call⟩ := run.path
  obtain ⟨_, _, _, _, reply⟩ := run.emptyArguments (scratch := scratch)
  have abi := call.abi scratch
  have mem := resumed u (shaEffect scratch u)
  generalize resume u 0xdead (shaEffect scratch u) = back at reply abi mem
  have answer : ShaAnswer ⟨op, []⟩ u back := by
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
    have fit := hj.trans_le (Sha256.sha256_length []).le
    exact (call.outside.byte gap fit).trans
      (shaResult_digest (bytes := []) _ _ call.len (by decide) run.input j hj)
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

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
