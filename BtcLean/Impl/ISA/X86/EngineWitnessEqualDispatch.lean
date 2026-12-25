import BtcLean.Impl.ISA.X86.EngineWitnessEqualOperands

/-!
  # The x86-64 btcd call to OP_EQUALVERIFY

  Checked claims:
  * The live opcode 136 at locking byte 23 reaches the linked
    handler with three charged operations, the original two pushes
    and both hash operands. No handler instruction has run yet.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

/-- The charged dispatch installs the real link and does not change
the four pending operands. The next script byte is OP_CHECKSIG. -/
def EqualCall (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v out : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  EqualPath permissions live m old 0 (window 0) (window 2)
    0x7318 0x5000 0x6000 0x9000 1 pk 23 25 4 2 3 v out ∧
  pk.drop 24 = [172] ∧ out.pc = btcdAMD64OpcodeEqualVerifyBase ∧
  readLE out.mem (out.regs 4) 8 = btcdAMD64DispatchOpcodeBase + 1541 ∧
  readLE out.mem (window 0 + 376) 8 = 3 ∧
  SliceAt out.mem (window 0 + 288) (window 2) 4 1003 ∧
  HashOperands out.mem sig h signature key ∧ EqualCode out.mem ∧
  readLE out.mem (out.regs 14 + 16) 8 = 0x7000

/-- At locking offset 23 the reader and the dispatcher follow the
two live tables to the actual OP_EQUALVERIFY handler. -/
theorem HashOriginWith.enterEqual {arg : Word} {heap : Memory}
    (origin : HashOriginWith m i arg sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 v)
    (operands : HashOperands v.mem sig h signature key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (enabled : EqualCode m)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (tail : (Script.payToPubKeyHashScript h).drop 23 = [136, 172]) (size : h.length = 20) :
    ∃ out, EqualCall m sig h signature key v out := by
  obtain ⟨_, _, _, _, ret, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have away := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have op : (Script.payToPubKeyHashScript h)[23]'ready.remaining.1 = 136 := by
    have byte := congrArg List.head? tail
    simpa [List.head?_drop, List.getElem?_eq_getElem ready.remaining.1] using byte
  obtain ⟨_, out, run⟩ := PushReady.equalVerify (capacity := word 25) (count := 2)
    ready (.of success) env images image ctx code stackClear clear away bound (by decide)
    (by decide) Dup.frame op enabled.table
  obtain ⟨u, w, _, _, charged, _, call⟩ := id run
  refine ⟨out, run, ?_, call.pc, call.link, (call.engine 376 8 (by decide)).trans charged.charged,
    ?_, operands.transfer src ctx ready.kept call.kept call.previous (retainedDigest run) size,
    enabled.after call.kept, ?_⟩
  · rw [show 24 = 23 + 1 by decide, ← List.drop_drop, tail]
    rfl
  · exact ⟨(call.engine 288 8 (by decide)).trans charged.header.1,
      (call.engine 296 8 (by decide)).trans charged.header.2.1,
      (call.engine 304 8 (by decide)).trans charged.header.2.2⟩
  rw [call.thread.1]
  exact (call.kept _ _ image.guard image.apart).trans guard

/-- The clear-flags path dispatches EQUALVERIFY with both comparison operands. -/
theorem HashOrigin.enterEqual {heap : Memory} (origin : HashOrigin m i sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 v)
    (operands : HashOperands v.mem sig h signature key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (enabled : EqualCode m)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (tail : (Script.payToPubKeyHashScript h).drop 23 = [136, 172]) (size : h.length = 20) :
    ∃ out, EqualCall m sig h signature key v out :=
  HashOriginWith.enterEqual origin.clear ready operands env images image src ctx
    code enabled guard tail size

/-- The actual linked dispatch follows the four-item execution
for every preceding choice of hash primitive scratch. -/
def EqualDispatch (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualReady i count sig h signature key fun _ z =>
    ∃ out, EqualCall m sig h signature key z out

/-- The selected pair of unlocking pushes reaches OP_EQUALVERIFY
with both complete comparison inputs, before the verdict. -/
theorem equalDispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualDispatch i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  apply HashThrough.continueWith (equalReady valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, _⟩
  refine ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, ?_⟩
  exact origin.enterEqual again operands (DigestLayout.setup ok) (DigestLayout.executeCode ok)
    (DigestLayout.parser ok) first second (DigestLayout.dispatchCode ok)
    (equalCode ok) (Segment.readField (i := 6) ok rfl) pushed.2.2.2.1 size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
