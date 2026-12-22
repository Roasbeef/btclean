import BtcLean.Impl.ISA.X86.EngineWitnessFlagEqual

/-!
  # The flagged x86-64 match reaches the linked CHECKSIG handler

  On a matching digest the verification helper returns nil. The
  next Step still has both original items and advances the tokenizer
  over the final byte of the selected locking script.

  Checked claims:
  * An empty signature reaches CHECKSIG on a matching hash.
  * The locking script retains its zero code separator.
  * The fourth charge reaches opcodeCheckSig with its actual saved link.
  * Its linked code, guard and constructor fields remain available.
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

/-- The comparison returns to Step and reaches the loaded CHECKSIG
entry with the original two items and all fixed fields intact. -/
structure ReachedCheckSig (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s z : State) (left right : Memory) (final : State) : Prop where
  /-- The successful verification returns through both linked epilogues. -/
  path : ∃ a b c d e y result out, ComparedHash m sig hash signature key s z a b c d e ∧
    VerifiedEqual m sig hash signature key e y left right ∧ EqualReturns y result ∧
    CheckReady m sig hash signature key result out ∧ CheckSigCall m sig hash signature key out final
  /-- The linked dispatch made the charged call to the actual handler. -/
  entry : final.pc = btcdAMD64OpcodeCheckSigBase ∧
    readLE final.mem (final.regs 4) 8 = btcdAMD64DispatchOpcodeBase + 2543 ∧
    readLE final.mem (window 0 + 376) 8 = 4
  /-- The executable handler and its helpers retain their code and guard. -/
  loaded : CheckSigCode final.mem
  /-- The fixed constructor fields survive the new Step and dispatch. -/
  fixed : LockFields (window 0) (window 1) s.mem final.mem
  /-- The code separator still has the value set at script entry. -/
  reset : readLE final.mem (window 0 + 168) 8 = 0
  /-- All live caller memory outside the allocated frame remains intact. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

/-- Equality reaches the measured CHECKSIG entry with the
original key and the nil or nonempty signature. -/
theorem ComparedHash.checkSigInitial
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) (left right : Memory) :
    ∃ final, ReachedCheckSig m sig hash signature key s z left right final := by
  obtain ⟨src, ctx⟩ := installedInputsInitial seq size ok
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have origin := run.origin built
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveInitial ok seq left right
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

/-- Equality reaches the loaded CHECKSIG call with both stack operands
before any signature encoding or verification result is supplied. -/
theorem ComparedHash.checkSig (test : ComparedHash m sig hash signature key s z a b c d e)
    (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) (left right : Memory) :
    ∃ final, ReachedCheckSig m sig hash signature key s z left right final := by
  exact ComparedHash.checkSigInitial test run built ok (.inl seq) size same left right

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
