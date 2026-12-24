import BtcLean.Impl.ISA.RV64.EngineWitnessHashOperands

/-!
  # The RV64 key-hash caller through OP_EQUALVERIFY dispatch

  Checked claims:
  * The actual limit check passes at depth four. Step returns
    false and nil, and the linked loop invokes it at byte 23.
  * The next read consumes OP_EQUALVERIFY, charges the third
    counted operation and enters opcodeEqualVerify. Both operands
    and the original scriptSig items are present at that call.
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

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- The direct hash push returns to the execution loop, which calls
Step again and reaches the selected handler with all four items. -/
def EqualCallFrom (m : Memory) (init : Nat → Word) (sig h : List UInt8)
    (signature key : Script.Token) (w v : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  (∃ mid u, Returns permissions w (· = mid) ∧
    mid.pc = btcdRV64ExecuteLoopBase + 40 ∧ mid.regs 10 = 0 ∧ mid.regs 11 = 0 ∧
    mid.regs 12 = 0 ∧ CheckedTrace permissions mid u ∧
    PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 23 25 4 3 2 u ∧
    CheckedTrace permissions u v ∧
    AtEqualVerify permissions live m old (window 0) (window 2)
      0x5000 0x6000 0x9000 1 pk 23 25 4 3 2 u v) ∧
  v.pc = btcdRV64OpcodeEqualVerifyBase ∧ v.regs 1 = btcdRV64DispatchOpcodeBase + 1632 ∧
  readLE v.mem (window 0 + 376) 8 = 3 ∧
  HashOperands m v.mem sig h signature key ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      init m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem v.mem

/-- The original caller starts the equality path with clear flags. -/
def EqualCall (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (w v : State) : Prop :=
  EqualCallFrom m (Split.regs i (Script.payToPubKeyHashScript h)) sig h signature key w v

/-- Dispatching EQUALVERIFY keeps the switched constructor's fixed
fields from the end of the previous push until entry to the actual handler. -/
theorem PushedHash.dispatchHolding (pushed : PushedHash m i sig h signature key z w)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ v, EqualCall m i sig h signature key w v ∧
      (FromConstructor m i sig h w.mem → FromConstructor m i sig h v.mem) := by
  obtain ⟨_, after, _, _, _, _, tail, start, ret, control⟩ := id pushed
  have clear := (objectsClear ret apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ ret
  obtain ⟨_, _, _, _, success⟩ := id ret
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have inside : 23 < (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    decide
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      u, run, same, ready⟩ :=
    after.nextStep ctx env images image (returnedFrame success).engine clear
      small inside (by decide)
  have byte : (Script.payToPubKeyHashScript h)[23] = 136 := by
    have got := congrArg List.head? tail
    simpa [List.head?_drop, List.getElem?_eq_getElem inside] using got
  obtain ⟨v, trace, call⟩ := PushReady.equalVerify (capacity := word 25)
    (r := Split.regs i (Script.payToPubKeyHashScript h)) ready (.inr rfl)
    (.of success) env images image ctx code dispatch (readable (by decide)) clear stackClear
    frame array (by decide) (by decide) small inside byte
  have keep (start : FromConstructor m i sig h w.mem) : FromConstructor m i sig h v.mem := by
    obtain ⟨_, read, _, mem⟩ := call.1
    have fixed : FromConstructor m i sig h u.mem := by
      rw [same, stored]
      exact start.index _
    exact fixed.charge read mem
  refine ⟨v, ?_, keep⟩
  refine ⟨⟨mid, u, ⟨before, mid, path, jump, last, rfl⟩, pc, no, nil, val, run,
    ready, trace, call⟩, call.2.1.1, call.2.1.2.1, call.2.2.charged,
    pushed.operands (same.trans stored) call size, start, ret,
    (control.trans ?_).trans call.2.2.control⟩
  rw [same, stored]
  exact PushControl.ordinalStore ..

/-- The actual post-push return is followed by Step and the
dispatcher's checked JAL to opcodeEqualVerify. -/
theorem PushedHash.dispatch (pushed : PushedHash m i sig h signature key z w)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (size : h.length = 20) :
    ∃ v, EqualCall m i sig h signature key w v := by
  obtain ⟨v, call, _⟩ := pushed.dispatchHolding env images image ctx code dispatch size
  exact ⟨v, call⟩

/-- Every choice of primitive scratch reaches the same linked
comparison call with the operands from its own checked path. -/
def EqualDispatchIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  HashThroughIn m i sig h signature key fun c =>
    ∃ t z w v, AfterPublication m i sig h signature key c t ∧
      ReadyHash m i sig h signature key t z ∧ PushedHash m i sig h signature key z w ∧
      EqualCall m i sig h signature key w v

/-- The same checkpoint in the original zero-filled caller. -/
def EqualDispatch (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualDispatchIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The selected input reaches the first instruction of the linked
EQUALVERIFY handler with charge three, before any comparison. -/
theorem equalDispatchIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualDispatchIn initial i sig h signature key := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  apply HashThroughIn.continueWith (keyHashPushedIn valid fit unlock size ok)
  rintro _ _ _ _ ⟨t, z, w, post, ready, pushed⟩
  obtain ⟨v, called⟩ := pushed.dispatch (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok)
    ctx (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))) size
  exact ⟨t, z, w, v, post, ready, pushed, called⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalDispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualDispatch i count sig h signature key :=
  equalDispatchIn valid fit unlock size (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
