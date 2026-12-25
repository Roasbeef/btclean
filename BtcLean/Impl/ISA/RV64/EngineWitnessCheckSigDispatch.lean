import BtcLean.Impl.ISA.RV64.EngineWitnessEqualFinished
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep

/-!
  # Reaching the RV64 CHECKSIG call from a matching EQUALVERIFY

  Checked claims:
  * The final locking byte selects opcodeCheckSig and leaves the
    cursor at 25, with ordinal four and four charged operations.
  * Both active stack items still point to their original data.
  * The chain of calls and service responses starts with the same
    selected input. No signature verification result is required.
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


/-- The last opcode has been read, charged and dispatched. The
engine retains its constructor control fields and both scriptSig items. -/
def CheckSigCallFrom (m : Memory) (init : Nat → Word) (sig h : List UInt8)
    (signature key : Script.Token) (z a : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  CheckedTrace permissions z a ∧
  AtCheckSig permissions live m old (window 0) (window 2)
    0x5000 0x6000 0x9000 1 pk 24 25 2 4 3 z a ∧
  a.pc = btcdRV64OpcodeCheckSigBase ∧ a.regs 1 = btcdRV64DispatchOpcodeBase + 2760 ∧
  readLE a.mem (window 0 + 376) 8 = 4 ∧
  PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature a.mem ∧
  PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key a.mem ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      init m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem a.mem

/-- The original CHECKSIG caller supplies clear flags. -/
def CheckSigCall (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (z a : State) : Prop :=
  CheckSigCallFrom m (Split.regs i (Script.payToPubKeyHashScript h)) sig h signature key z a

/-- The next Step reads the represented final byte and passes
the engine and opcode record to the linked CHECKSIG target. -/
theorem CheckReadyFrom.dispatch {init : Nat → Word} (thread : init 27 = 0x6000)
    (check : CheckReadyFrom m init sig h signature key result z)
    (last : z.mem (0x9000 + word 24) = 172)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ a, CheckSigCallFrom m init sig h signature key z a := by
  obtain ⟨_, ready, first, second, start, ret, control⟩ := check
  have clear := (objectsClear ret apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ ret
  obtain ⟨_, _, _, _, success⟩ := id ret
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have inside : 24 < (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    decide
  have byte : (Script.payToPubKeyHashScript h)[24] = 172 := by
    rw [ready.kept.byte ctx.backing ctx.outside.1 inside, ctx.contents 24 inside] at last
    exact UInt8.toBitVec_inj.mp last
  rw [← thread] at ready image ctx
  obtain ⟨a, trace, call⟩ := PushReady.checkSig (r := init) (capacity := word 25)
    ready (.inr rfl)
    (.of success) env images image ctx code dispatch (readable (by decide)) clear stackClear
    frame array (by decide) (by decide) small inside byte
  rw [thread] at call
  have saved := call.2.2
  exact ⟨a, trace, call, call.2.1.1, call.2.1.2.1, saved.charged,
    first.keep saved.previous (by decide) saved.kept,
    second.keep saved.previous (by decide) saved.kept, start, ret, control.trans saved.control⟩

/-- The clear-flags caller dispatches the same final locking byte. -/
theorem CheckReady.dispatch (check : CheckReady m i sig h signature key result z)
    (last : z.mem (0x9000 + word 24) = 172)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ a, CheckSigCall m i sig h signature key z a :=
  CheckReadyFrom.dispatch (init := Split.regs i (Script.payToPubKeyHashScript h)) rfl
    check last env images image ctx code dispatch size

/-- The checked execution reaches the CHECKSIG handler before
executing its first instruction, for all admitted scratch states. -/
def CheckSigDispatchIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out u, ∀ stringScratch boxScratch : Memory, ∃ y result z a,
      VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch ∧
      EqualReturns y result ∧ CheckReady m i sig h signature key result z ∧
      CheckSigCall m i sig h signature key z a

/-- The same checkpoint in the original zero-filled caller. -/
def CheckSigDispatch (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  CheckSigDispatchIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- A matching commitment reaches CHECKSIG with the selected
signature and key. No encoding or validity check is assumed. -/
theorem checkSigDispatchIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigDispatchIn initial i sig h signature key := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  apply EqualThroughIn.continueWith (equalFinishedIn valid fit unlock size ok)
  rintro _ _ _ _ _ ⟨s, out, u, post⟩
  refine ⟨s, out, u, fun left right => ?_⟩
  obtain ⟨y, result, done, ret, endpoint⟩ := post left right
  rw [EqualEndpoint, ite_eq_left same] at endpoint
  obtain ⟨z, check, last⟩ := endpoint
  obtain ⟨a, call⟩ := check.dispatch last (DigestLayout.setupIn ok).1 images
    (DigestLayout.imageIn ok)
    ctx (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))) size
  exact ⟨y, result, z, a, done, ret, check, call⟩

/-- The original caller specializes this path to its initial memory. -/
theorem checkSigDispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigDispatch i count sig h signature key :=
  checkSigDispatchIn valid fit unlock size same (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
