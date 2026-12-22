import BtcLean.Impl.ISA.RV64.EngineWitnessProofUpper

/-!
  # RV64 exceptional signing dispatch to the linked ECDSA helper

  Checked claims:
  * The nil-cache route reaches the measured verification entry.
  * The same caller supplies both guards and the three original links.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The reached crypto entry is linked to the digest return and to
the original caller, with both loaded checkers still available. -/
structure ProofAt (j c g : State) : Prop where
  /-- Both checked helper calls start at the actual digest result. -/
  path : ∃ e f, ProofDispatch c e ∧ ProofRoute e f ∧ ProofInvoke c f g
  /-- These are the upper words used to form the checker record. -/
  upper : ProofUpper j.mem c.mem
  /-- All original code and scripts outside the stack survive. -/
  kept : Core.Heap.Preserved live old 296 j.mem g.mem
  /-- The split stack guard remains in the same goroutine. -/
  guard : readLE g.mem (0x6000 + 16) 8 = 0x7000
  /-- The saved base verifier link names its actual wrapper. -/
  wrapper : readLE g.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68
  /-- The dispatcher is executable. -/
  helper : ProofCode g.mem btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck
  /-- The primitive starts at the mapped executable target. -/
  code : ProofCode g.mem btcdRV64ECDSAVerifyBase btcdRV64ECDSAVerify

/-- The guard lies below the stack and outside all helper writes. -/
theorem proofGuard (held : Core.Heap.Preserved live old 296 m heap)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000) : readLE heap (0x6000 + 16) 8 = 0x7000 :=
  (held _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans guard

/-- The measured signatures, engine and three calls reach the exact ECDSA entry. -/
theorem VerifierDigest.presentWith {bits : Word} {msgBytes : List UInt8} {parsed : State}
    (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h signature.data method j t u)
    (result : RemovalResult h signature.data j s t)
    (origin : ProofOrigin m i signature key method a parsed j bits)
    (rem : RemovalCall m h signature parsed x j) (images : Segment.Installed m proofImages) :
    ∃ g, ProofAt j c g := by
  have after := ret.kept
  rw [entry.mem] at after
  have kept := result.kept.trans after
  have upper := ret.top entry
  obtain ⟨e, dispatch⟩ := ret.dispatch (origin.site.code.after kept)
    ((upper _ _ (by decide) (by decide)).trans origin.site.pointer)
    ((upper _ _ (by decide) (by decide)).trans origin.site.engine)
    ((upper _ _ (by decide) (by decide)).trans origin.cache)
  have early := kept.trans dispatch.kept
  obtain ⟨f, route⟩ := dispatch.route ((rem.code 7 rfl).after early) (proofGuard early rem.guard)
  have mid := early.trans route.kept
  obtain ⟨g, invoke⟩ := route.invoke dispatch
    ((proofCode images 1 rfl).after (origin.site.kept.trans mid)) (proofGuard mid rem.guard)
  have last := kept.trans (invoke.kept dispatch route)
  have all := origin.site.kept.trans last
  refine ⟨g, ⟨e, f, dispatch, route, invoke⟩, upper, last, proofGuard last rem.guard, ?_,
    (proofCode images 1 rfl).after all, (proofCode images 0 rfl).after all⟩
  rw [invoke.mem, route.mem, DisjointRead.read_store, DisjointRead.read_store,
    dispatch.frame _ _ (separate (by decide) (by decide) (by decide)),
    ret.upper _ _ (by decide) (by decide) (separate (by decide) (by decide) (by decide)),
    entry.mem, result.wrapper]
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The clear-flag digest reaches the linked verification primitive. -/
theorem VerifierDigest.present {msgBytes : List UInt8} {parsed : State}
    (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h signature.data method j t u)
    (result : RemovalResult h signature.data j s t)
    (origin : ProofOrigin m i signature key method a parsed j)
    (rem : RemovalCall m h signature parsed x j) (images : Segment.Installed m proofImages) :
    ∃ g, ProofAt j c g :=
  ret.presentWith entry result origin rem images

/-- On missing-output SINGLE, three checked calls reach the actual ECDSA entry. -/
theorem SingleReturned.presentWith {bits : Word} {parsed : State} (ret : SingleReturned u b c)
    (entry : LegacyHashAt m body i h signature.data method j t u)
    (result : RemovalResult h signature.data j s t)
    (origin : ProofOrigin m i signature key method a parsed j bits)
    (rem : RemovalCall m h signature parsed x j) (images : Segment.Installed m proofImages) :
    ∃ g, ProofAt j c g :=
  ret.verifier.presentWith entry result origin rem images

/-- The clear-flag exceptional digest reaches the same primitive. -/
theorem SingleReturned.present {parsed : State} (ret : SingleReturned u b c)
    (entry : LegacyHashAt m body i h signature.data method j t u)
    (result : RemovalResult h signature.data j s t)
    (origin : ProofOrigin m i signature key method a parsed j)
    (rem : RemovalCall m h signature parsed x j) (images : Segment.Installed m proofImages) :
    ∃ g, ProofAt j c g :=
  ret.presentWith entry result origin rem images

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
