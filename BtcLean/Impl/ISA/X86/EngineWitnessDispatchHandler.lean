import BtcLean.Impl.ISA.X86.EngineWitnessDispatchLocals

/-!
  # The signature checker restores the x86-64 CHECKSIG frame

  Checked claims:
  * Both pop results and the three live saved words survive to the handler.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {q r r' x' last q' y' : State}

/-- The result is tested in the original handler after reloading
the same signature length and engine from its saved slots. -/
structure DispatchHandler (s last : State) (signature : Script.Token)
    (bits : Word := 0) : Prop where
  /-- The caller is at its actual post-verification instruction. -/
  pc : last.pc = btcdAMD64OpcodeCheckSigBase + 2331
  /-- The stack has returned to the handler's local area. -/
  top : last.regs 4 = resultSP
  /-- The goroutine is preserved. -/
  thread : last.regs 14 = 0x6000
  /-- The popped engine is still the original receiver. -/
  engine : readLE last.mem (resultSP + 1096) 8 = window 0
  /-- The original full length is available for the reload. -/
  width : readLE last.mem (resultSP + 352) 8 = word signature.data.length
  /-- The original opcode dispatcher's return address remains intact. -/
  link : readLE last.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543
  /-- Both pops, the original engine state and the thread base survive. -/
  origin : SigOrigin s last bits

/-- The actual calls and bounded service effects preserve the measured
caller slots above the nested verifier and all engine fields outside
the two pops. The returned Boolean may have either value. -/
theorem CryptoReturned.handlerWith {bits : Word}
    (ret : CryptoReturned r' result last)
    (grant : CryptoGrant scratch f result) (crypto : CryptoAt q' e f)
    (selector : SelectorAt q' e) (reached : DispatchAt j y' q')
    (before : q'.fsBase = j.fsBase ∧ Core.Heap.Preserved live old 296 j.mem q'.mem)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x) (checked : SigVerifierCall q r)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out)
    (policy : readLE out.mem (window 0 + 424) 8 = 0 ∧ readLE out.mem (window 0) 4 = bits)
    (call : CheckSigCall m sig h signature key z s) : DispatchHandler s last signature bits := by
  have savedAbove (addr : Word) (len : Nat)
      (lo : resultSP.toNat ≤ addr.toNat) (hi : addr.toNat + len ≤ patternPtr.toNat) :
      readLE last.mem addr len = readLE q.mem addr len := by
    have fit := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
    rw [ret.mem, grant.frameAll crypto selector _ _ (separate (by decide) fit
      (.inl (le_trans (by decide) lo))), reached.upper _ _ (le_trans (by decide) lo) hi,
      invoke.frame step _ _ (separate (by decide) fit (.inl (le_trans (by decide) lo))),
      checked.2.2, DisjointRead.read_store (separate (by decide) fit
        (.inl (le_trans (by decide) lo)))]
  have links := copy.linksWith built back choice run verifier parser call
  obtain ⟨t, pops, base⟩ := verifier
  have first := SigLocals.frame (baseFrame base) (by decide) (by decide)
  have next := first.trans (.frame parser.2.2 (by decide) (by decide))
  have restored := SigLocals.frame (built.through back choice run) (by decide) (by decide)
  have moved := restored.trans (.frame copy.frame (by decide) (by decide))
  have saved := (SigLocals.frame (invoke.frame step) (by decide) (by decide)).trans
    (ret.locals grant crypto selector reached before.2)
  have post := (moved.trans (.frame route.frame (by decide) (by decide))).trans saved
  have held := next.trans post
  have higher : EqualKept s.mem last.mem := fun x n span gap depth =>
    (held _ _ span gap).trans (pops.path.keep
      (gap.storeField (checkFrame.toNat - 0x7000) 1400 (by decide)) depth)
  obtain ⟨_, _, _, _, _, _, _, head, _⟩ := id call
  refine ⟨ret.pc, ret.caller.1, ret.caller.2.2.1.trans
    (grant.caller.2.2.1.trans crypto.caller.2.2.1), ?_, ?_, ?_,
    ⟨higher, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact (savedAbove _ _ (by decide) (by decide)).trans links.1
  · exact (savedAbove _ _ (by decide) (by decide)).trans links.2.1
  · exact (savedAbove _ _ (by decide) (by decide)).trans links.2.2.2
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.1
  · exact (held _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans pops.empty.2
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.2.2
  · exact (post _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans policy.1
  · exact (post _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans policy.2
  · exact (savedAbove _ _ (by decide) (by decide)).trans links.2.2.1
  obtain ⟨_, _, _, _, _, _, tls, _, _, second⟩ := pops.path
  refine ⟨?_, ?_, ?_⟩
  · rw [ret.caller.2.2.2.1, grant.caller.2.2.2.1, crypto.caller.2.2.2.1,
      before.1, invoke.thread.2.1, route.stack.2.2.2.1, copy.stack.2.2.2.1, built.abi.2.1,
      back.abi.2.1, parser.2.1.2.1, base.frame.2.2.2.1, second.2.2.2.2.2.1, tls]
  · rw [ret.caller.2.2.2.2.1, grant.caller.2.2.2.2.1, crypto.caller.2.2.2.2.1]
  rw [ret.caller.2.2.2.2.2, grant.caller.2.2.2.2.2, crypto.caller.2.2.2.2.2]

/-- The clear-flag caller recovers the same CHECKSIG state. -/
theorem CryptoReturned.handler (ret : CryptoReturned r' result last)
    (grant : CryptoGrant scratch f result) (crypto : CryptoAt q' e f)
    (selector : SelectorAt q' e) (reached : DispatchAt j y' q')
    (before : q'.fsBase = j.fsBase ∧ Core.Heap.Preserved live old 296 j.mem q'.mem)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x) (checked : SigVerifierCall q r)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s) : DispatchHandler s last signature :=
  ret.handlerWith grant crypto selector reached before invoke step checked route copy built back
    choice run entry.context.call.path entry.path ⟨entry.fixed.legacy.2.2, entry.fixed.legacy.2.1⟩
    call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
