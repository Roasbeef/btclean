import BtcLean.Impl.ISA.X86.EngineWitnessFlagCheckSig
import BtcLean.Impl.ISA.X86.EngineWitnessFlagReject
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyEqual

/-!
  # The x86-64 equality branches for an empty public key

  The observed commitment determines whether EQUALVERIFY returns an
  error or the two original items reach the CHECKSIG handler.

  Checked claims:
  * A different commitment returns error 21 and a false verdict.
  * An equal commitment reaches the measured CHECKSIG entry with the
    original signature, empty key, fixed fields and code separator.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m first second third : Memory} {s u z a b c d e : State} {flags : Script.Flags}

/-- A mismatch with the empty key's digest returns error 21 for
every scratch image, preserving the caller's original fields. -/
theorem ComparedHash.rejectZeroKey
    (test : ComparedHash m sig hash signature ⟨op, []⟩ s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (different : Hash160.hash160 [] ≠ hash)
    (left right : Memory) :
    ∃ final, Mismatch m sig hash signature ⟨op, []⟩ s z left right final := by
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveZeroKey ok seq left right
  obtain ⟨final, rejected⟩ :=
    back.reject done different (DigestLayout.executeCodeIn ok) (DigestLayout.dropCodeIn ok)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, verdict, _, _, _, unchanged, kept⟩ := id rejected
  refine ⟨final, ⟨a, b, c, d, e, y, result, test, done, back, rejected⟩, verdict, ?_, kept⟩
  rw [unchanged]
  exact fixed

/-- On a match the caller reaches CHECKSIG with the actual signature
and the original zero-length key still present in its stack. -/
theorem ComparedHash.checkSigZeroKey
    (test : ComparedHash m sig hash signature ⟨op, []⟩ s z a b c d e)
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20)
    (same : Hash160.hash160 [] = hash) (left right : Memory) :
    ∃ final, ReachedCheckSig m sig hash signature ⟨op, []⟩ s z left right final := by
  obtain ⟨src, ctx⟩ := installedInputsZeroKey seq size ok
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have origin := run.origin built
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveZeroKey ok seq left right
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
