import BtcLean.Impl.ISA.Spend.KeyHashVerifierRemoval
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagHashCall
import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashCall

/-!
  # The two measured legacy signing entries after a successful parse

  The parser's nil result selects the verifier. Each target independently
  allocates a push encoding and scans the locking script. The resulting
  slices reach calcSignatureHash in the original base verifier.

  Checked claims:
  * Every removal reply yields the selected body, input and signing script.
  * Both callees still expose the original engine flags.
  * A parse error still reaches the public Execute return.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory)

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {body : TxBody}
  {ok : Bool} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- Each target either returns from Execute on a parse error or runs
the removal helper and reaches the measured signing entry. Each
continuation is attached to that same entry state. -/
structure SigningReachedAt (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token) (method : UInt8)
    (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State)
    (rf : Btcd.RiscV.State) (xf : X86.State) (ok : Bool)
    (rvAfter : Btcd.RiscV.State → Btcd.RiscV.State → Prop)
    (xAfter : X86.State → X86.State → X86.State → Prop) : Prop where
  /-- The RV64 handler reaches its next call with the same engine. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y c d j k,
        RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧
        RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d ∧
        RV64.EngineWitness.WithWitness.HandlerRoute mr flags i signature key method p d j k ∧
        (j.regs 13 = 0 → ∃ next,
          RV64.EngineWitness.WithWitness.RemovalReached mr flags i hash signature p k next ∧
          RV64.EngineWitness.WithWitness.RemovalScan hash signature next fun final =>
            ∃ callee, RV64.EngineWitness.KeyHash.LegacyHashAt mr body i hash signature.data
              method next final callee ∧ rvAfter next callee) ∧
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
      (j.regs 7 = 0 → ∃ next,
        X86.EngineWitness.WithWitness.RemovalReached mx flags i hash signature q k next ∧
        X86.EngineWitness.WithWitness.RemovalScan hash signature next fun final =>
          ∃ callee, X86.EngineWitness.KeyHash.LegacyHashAt mx body i hash signature.data
            method next final callee ∧ xAfter k next callee) ∧
      X86.EngineWitness.KeyHash.ClassifiedThrough signature key j k fun e =>
        ∃ f last, X86.EngineWitness.KeyHash.SigStep mx i sig hash xf e f last
          (X86.EngineWitness.WithWitness.registers flags i (payToPubKeyHashScript hash))
          (btcdFlagArgument flags) ∧
          X86.EngineWitness.WithWitness.ParseErrorReturn mx last ok

/-- An entry-only continuation can ignore the earlier verifier and
removal frames while retaining the exact same execution path. -/
abbrev SigningReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token) (method : UInt8)
    (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State)
    (rf : Btcd.RiscV.State) (xf : X86.State) (ok : Bool)
    (rvAfter : Btcd.RiscV.State → Prop) (xAfter : X86.State → Prop) : Prop :=
  SigningReachedAt mr mx flags body i sig hash signature key method p q a b rf xf ok
    (fun _ => rvAfter) (fun _ _ => xAfter)

/-- The selected transaction, original flags and final signature byte
reach the actual hash callees on both successful parser paths. -/
theorem RemovalsReached.sign
    (done : RemovalsReached mr mx flags body i sig hash signature key method p q a b rf xf ok)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    SigningReached mr mx flags body i sig hash signature key method p q a b rf xf ok
      (fun u => ConstructorView mr u.mem flags i)
      (fun v => ConstructorView mx v.mem flags i) := by
  constructor
  · apply done.rvPath.continueWith
    rintro u ⟨w, y, c, d, j, k, result, choice, back, route, success, terminal⟩
    refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal, _⟩ := success good
    exact ⟨next, removal, removal.sign route parser.rvCall run.rvCaller size good⟩
  apply done.xPath.continueWith
  rintro u ⟨w, y, c, d, j, k, result, choice, back, route, success, terminal⟩
  refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal, _⟩ := success good
  exact ⟨next, removal, removal.sign route parser.xCall calls.xCall seq run.xCaller size good⟩

/-- A proof about a measured signing entry extends the path for every
scratch choice without rebuilding the parser or changing its reply. -/
theorem SigningReached.advance
    {r₁ r₂ : Btcd.RiscV.State → Prop} {x₁ x₂ : X86.State → Prop}
    (done : SigningReached mr mx flags body i sig hash signature key method p q a b rf xf ok r₁ x₁)
    (rvStep : ∀ {j t u},
      RV64.EngineWitness.KeyHash.LegacyHashAt mr body i hash signature.data method j t u →
      r₁ u → r₂ u)
    (xStep : ∀ {j t u},
      X86.EngineWitness.KeyHash.LegacyHashAt mx body i hash signature.data method j t u →
      x₁ u → x₂ u) :
    SigningReached mr mx flags body i sig hash signature key method p q a b rf xf ok r₂ x₂ := by
  constructor
  · apply done.rvPath.continueWith
    rintro u ⟨w, y, c, d, j, k, result, choice, back, route, success, terminal⟩
    refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal, scan⟩ := success good
    refine ⟨next, removal, scan.continueWith ?_⟩
    rintro _ _ _ ⟨callee, entry, rest⟩
    exact ⟨callee, entry, rvStep entry rest⟩
  apply done.xPath.continueWith
  rintro u ⟨w, y, c, d, j, k, result, choice, back, route, success, terminal⟩
  refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal, scan⟩ := success good
  refine ⟨next, removal, scan.continueWith ?_⟩
  rintro _ _ _ ⟨callee, entry, rest⟩
  exact ⟨callee, entry, xStep entry rest⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
