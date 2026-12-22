import BtcLean.Impl.ISA.RV64.EngineWitnessEqualLeave

/-!
  # RV64 Step after a matching OP_EQUALVERIFY

  Checked claims:
  * A match returns with four locking opcodes consumed, the byte
    cursor at 24 and the charge at three.
  * The two original unlocking items remain available on reentry.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}

variable {y : State}

variable {stringScratch boxScratch : Memory}

variable {result final : State}


/-- The verified match returns to Step's depth check with the same
two-item header, ordinal three, charge three and tokenizer cursor 24. -/
theorem EqualReturns.afterFrom {init : Nat → Word} (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (same : Hash160.hash160 key.data = h) (call : EqualCallFrom m init sig h signature key w v)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 24 25 2 3 3 result := by
  have pair := run.value done.result
  rw [ite_eq_left same] at pair
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  obtain ⟨_, pc, top, g, mem, _, _, calls⟩ := run
  have kept := done.higher
  have head := done.main
  have retained := done.kept
  rw [← mem] at kept head retained
  have current := entry.2.2
  have prior := current.input
  refine ⟨pc, top, g, pair.1, pair.2, ?_, calls, head,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside retained,
      ?_, ?_, (env.after retained).disabled⟩, ?_, ?_, ?_, retained⟩
  · simp (disch := decide) only [PushFields, kept.read]
    exact current.fields
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.basePtr
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.size
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact prior.view.cursor
  · exact fun j hj => (retained.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.capacity
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.clear
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact current.current
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans current.opcode
  exact (kept.read _ _ (by decide) (by decide) (by decide)).trans current.charged

/-- The clear-flags match resumes the depth check on the original two items. -/
theorem EqualReturns.after (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (same : Hash160.hash160 key.data = h) (call : EqualCall m i sig h signature key w v)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 24 25 2 3 3 result :=
  EqualReturns.afterFrom run done same call env image ctx

/-- The checked nil return and next call reach Step with
CHECKSIG next, preserving the original two scriptSig items. -/
def CheckReadyFrom (m : Memory) (init : Nat → Word) (sig h : List UInt8)
    (signature key : Script.Token) (result z : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  (∃ mid, Returns permissions result (· = mid) ∧
    mid.pc = btcdRV64ExecuteLoopBase + 40 ∧ mid.regs 10 = 0 ∧
    mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid z) ∧
  PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 24 25 2 4 3 z ∧
  PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature z.mem ∧
  PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key z.mem ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      init m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem z.mem

/-- The original caller resumes Step with clear flags. -/
def CheckReady (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (result z : State) : Prop :=
  CheckReadyFrom m (Split.regs i (Script.payToPubKeyHashScript h)) sig h signature key result z

/-- A matching EQUALVERIFY writes just the next opcode index
on the way from the Step depth test to the next Step call. -/
theorem EqualReturns.advanceStoreFrom {init : Nat → Word} (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (same : Hash160.hash160 key.data = h) (call : EqualCallFrom m init sig h signature key w v)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ z, CheckReadyFrom m init sig h signature key result z ∧
      z.mem = storeLE 8 result.mem (window 0 + 160) 4 := by
  have after := run.afterFrom done same call env image ctx
  obtain ⟨_, _, _, _, _, start, ret, control⟩ := id call
  have clear := (objectsClear ret apart).1
  have oldRet := ret
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      z, trace, next, ready⟩ :=
    after.nextStep ctx env images image engine clear small (by rw [keyHashLength size]; decide)
      (by decide)
  have sep : DisjointRead (window 0) 440 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  have slots : PriorSlots (window 2) 2 y.mem z.mem := by
    rw [next, stored, run.2.2.2.2.1]
    exact priorSlots_index sep (by decide) _ _
  refine ⟨z, ?_, next.trans stored⟩
  refine ⟨⟨mid, ⟨before, mid, path, jump, last, rfl⟩, pc, no, nil, val, trace⟩,
    ready, done.first.keep slots (by decide) ready.kept,
    done.second.keep slots (by decide) ready.kept, start, oldRet,
    (control.trans done.higher.control).trans ?_⟩
  rw [next, stored, run.2.2.2.2.1]
  exact PushControl.ordinalStore ..

/-- With clear flags only the opcode index changes at the next Step. -/
theorem EqualReturns.advanceStore (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (same : Hash160.hash160 key.data = h) (call : EqualCall m i sig h signature key w v)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ z, CheckReady m i sig h signature key result z ∧
      z.mem = storeLE 8 result.mem (window 0 + 160) 4 :=
  EqualReturns.advanceStoreFrom run done same call env images image ctx size

/-- The depth and end tests reach the last locking opcode after
the fourth completed operation. Only the opcode index advances. -/
theorem EqualReturns.advance (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (same : Hash160.hash160 key.data = h) (call : EqualCall m i sig h signature key w v)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ z, CheckReady m i sig h signature key result z := by
  obtain ⟨z, next, _⟩ := run.advanceStore done same call env images image ctx size
  exact ⟨z, next⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
