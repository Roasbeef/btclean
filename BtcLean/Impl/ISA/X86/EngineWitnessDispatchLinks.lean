import BtcLean.Impl.ISA.X86.EngineWitnessDispatchExit

/-!
  # The four protected caller links

  Checked claims:
  * The service and intervening frames preserve the actual
    selector, dispatcher, verifier and handler return addresses.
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


variable {r : State}

/-- The caller of the primitive still has both local saved BPs and
the three links above the response. -/
theorem CryptoGrant.inner (grant : CryptoGrant scratch f s) (call : CryptoAt d e f)
    (route : SelectorAt d e) (reached : DispatchAt j y d) :
    readLE s.mem (ecdsaSP + 80) 8 = selectorSP + 24 ∧
    readLE s.mem selectorSP 8 = btcdAMD64CheckSignatureBase + 38 ∧
    readLE s.mem (selectorSP + 24) 8 = removalSP + 160 ∧
    readLE s.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 269 := by
  have saved := grant.frame
  have frame := grant.frameAll call route
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [saved _ _ (separate (by decide) (by decide) (by decide)),
      call.mem, DisjointRead.read_store, readLE_store64, route.caller.2.1]
    exact separate (by decide) (by decide) (by decide)
  · rw [saved _ _ (separate (by decide) (by decide) (by decide)),
      call.mem, DisjointRead.read_store, DisjointRead.read_store, route.mem, readLE_store64]
    all_goals exact separate (by decide) (by decide) (by decide)
  · rw [saved _ _ (separate (by decide) (by decide) (by decide)),
      call.mem, DisjointRead.read_store, DisjointRead.read_store, route.mem,
      DisjointRead.read_store, readLE_store64, reached.call.caller.2.1]
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), ← reached.call.caller.1]
  exact reached.link

/-- The current verifier's BP and the two outer links and BP are
the exact saved values at the entry to signature removal. -/
theorem CryptoGrant.outer (grant : CryptoGrant scratch f s) (call : CryptoAt d e f)
    (route : SelectorAt d e) (reached : DispatchAt j y d) (invoke : RemovalEntry r x j) :
    readLE s.mem (removalSP + 160) 8 = methodSP + 24 ∧
    readLE s.mem methodSP 8 = btcdAMD64SigVerifierVerifyBase + 61 ∧
    readLE s.mem (methodSP + 24) 8 = r.regs 5 ∧
    readLE s.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331 := by
  have frame := grant.frameAll call route
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [frame _ _ (separate (by decide) (by decide) (by decide)),
      reached.upper _ _ (by decide) (by decide)]
  · exact invoke.bp
  · exact invoke.wrapper
  · exact invoke.saved
  exact invoke.handler

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
