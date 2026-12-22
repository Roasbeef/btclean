import BtcLean.Impl.ISA.Spend.KeyHashVerifierRoute
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessFlagTerminal

/-!
  # Both linked btcd returns on malformed CHECKSIG inputs

  All parser and classifier scratch remains universally quantified.
  A nonnil parse error reaches the public Execute return, where
  the error table is tested against the original Script verdict.
  The nil interface retains the verifier call and its receiver.

  Checked claims:
  * Each public error return agrees with the selected Script spend.
  * The measured flags and transaction survive to each branch.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- Every parser response reaches the real verifier or the public
error return for each subsequent pair of classifier scratch values. -/
structure TerminalsReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token) (method : UInt8)
    (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State)
    (rf : Btcd.RiscV.State) (xf : X86.State) (ok : Bool) : Prop where
  /-- The RV64 handler reaches its next call with the same engine. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y c d j k,
        RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧
        RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d ∧
        RV64.EngineWitness.WithWitness.HandlerRoute mr flags i signature key method p d j k ∧
        readLE k.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt k.mem (p.regs 16 + 8) i body ∧
        RV64.EngineWitness.KeyHash.ClassifiedThrough signature key j k fun e =>
          ∃ f last, RV64.EngineWitness.KeyHash.SigStep mr i sig hash rf e f last
            (RV64.EngineWitness.WithWitness.registers flags i (payToPubKeyHashScript hash))
            (btcdFlagArgument flags) ∧
            RV64.EngineWitness.WithWitness.ParseErrorReturn mr last ok
  /-- The x86-64 handler reaches its next call with the same engine. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ w y c d j k,
      X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v w ∧
      X86.EngineWitness.KeyHash.VerifierSelected q w y ∧
      X86.EngineWitness.WithWitness.VerifierResult mx flags i signature key method q y c d ∧
      X86.EngineWitness.WithWitness.HandlerRoute mx flags i signature key method q d j k ∧
      readLE k.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt k.mem (q.regs 9 + 8) i body ∧
      X86.EngineWitness.KeyHash.ClassifiedThrough signature key j k fun e =>
        ∃ f last, X86.EngineWitness.KeyHash.SigStep mx i sig hash xf e f last
          (X86.EngineWitness.WithWitness.registers flags i (payToPubKeyHashScript hash))
          (btcdFlagArgument flags) ∧
          X86.EngineWitness.WithWitness.ParseErrorReturn mx last ok

/-- The two original engines reach CHECKSIG with the same inputs.
If the key or signature fails to parse, each returned error interface
has the same nil test as the selected transaction's Script verdict. -/
theorem RoutesReached.terminal {tx : Tx} {coins : List Coin} {coin : Coin}
    (routes : RoutesReached mr mx flags tx.body i signature key method p q a b)
    (path : ParserDecision flags coins i tx input coin hash signature key)
    (parser : ParserReached mr mx flags tx.body i signature key r g p q)
    (calls : VerifierReached mr mx flags tx.body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags tx.body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags tx.body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    TerminalsReached mr mx flags tx.body i sig hash signature key method p q a b rf xf
      (scriptCheck flags coins i tx) := by
  have failed : ¬ (keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) →
      scriptCheck flags coins i tx = false := by
    intro bad
    apply path.2.2.1
    by_cases good : keyParses key.data = true
    · exact Or.inr (Bool.eq_false_iff.mpr fun ok => bad ⟨good, ok⟩)
    exact Or.inl (Bool.eq_false_iff.mpr good)
  obtain ⟨rd, xd⟩ := run.digestImages
  constructor
  · apply routes.rvPath.continueWith
    rintro u ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained⟩
    refine ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained, ?_⟩
    have done := route.terminal back choice result parser.rvCall calls.rvCall check.rvPath rd size
    by_cases nil : j.regs 13 = 0
    · refine ⟨done.1, ?_⟩
      have arm := done.2
      rw [ite_eq_left nil] at arm ⊢
      exact arm
    rw [failed (mt done.1.mpr nil)]
    exact done
  apply routes.xPath.continueWith
  rintro u ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained⟩
  refine ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained, ?_⟩
  have done := route.terminal back choice result parser.xCall calls.xCall check.xPath
    run.xPath seq xd size
  by_cases nil : j.regs 7 = 0
  · refine ⟨done.1, ?_⟩
    have arm := done.2
    rw [ite_eq_left nil] at arm ⊢
    exact arm
  rw [failed (mt done.1.mpr nil)]
  exact done

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
