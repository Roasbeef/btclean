import BtcLean.Impl.ISA.X86.EngineWitnessFlagCheckSig
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushEqual
import BtcLean.Impl.ISA.X86.EngineWitnessPushInstalledReady

/-!
  # The comparison reaches CHECKSIG on x86-64

  Checked claims:
  * Equality reaches the measured CHECKSIG entry with the original key and the empty or
    nonempty signature.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z a b c d e : State} {flags : Script.Flags}

/-- Equality reaches the measured CHECKSIG entry with the
original key and the empty or nonempty signature. -/
theorem ComparedHash.checkSigForPushes
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : KeyHashPushes sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) (left right : Memory) :
    ∃ final, ReachedCheckSig m sig hash signature key s z left right final := by
  obtain ⟨src, ctx⟩ := installedInputsForPushes seq size ok
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have origin := run.origin built
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveForPushes ok seq left right
  have fields := back.input done test.test test.call env image ctx
  obtain ⟨out, ready, frame⟩ := back.advanceFramedWith done same fields origin env images image
    src ctx size test.call.2.1
  obtain ⟨final, call⟩ := ready.dispatchWith (ready.nextByte ctx size) origin env images image
    src ctx (DigestLayout.dispatchCodeIn ok) size
  obtain ⟨_, _, path, _, jump, _, handler⟩ := call.1
  have held : ∀ addr n, FixedRead addr n → readLE final.mem addr n = readLE result.mem addr n := by
    intro addr n read
    obtain ⟨slot, stack, main, index, tok, depth, _⟩ := read.dup
    rw [handler.memory]
    exact ((stack.storeField 128 8 (by decide)).read_store _ _).trans
      ((read.counted path jump).trans (frame _ _ slot main index tok depth))
  refine ⟨final, ⟨a, b, c, d, e, y, result, out, test, done, back, ready, call⟩,
    ⟨call.2.1, call.2.2.1, call.2.2.2.1⟩, call.loadedIn ok,
    fun addr n keep => (held _ _ (.inl keep)).trans (fixed addr n keep), ?_, handler.kept⟩
  refine (held _ _ (.inr ⟨rfl, rfl⟩)).trans ?_
  rw [back.memory]
  have slot : FixedRead (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  exact (done.higher test.test _ _
    (slot.held (priorSpan (by decide)) (priorSpan (by decide)))
    (separate (by decide) (by decide) (by decide)) slot.dup.2.2.2.2.2.1).trans test.reset

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
