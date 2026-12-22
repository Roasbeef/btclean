import BtcLean.Impl.ISA.X86.EngineWitnessDispatchFrame

/-!
  # Supplying the engine cache from the checked caller

  Checked claims:
  * The actual cache read is nil. The same verifier and
    protected executable images reach the next method.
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


variable {h : List UInt8} {q r : State}

/-- The earlier engine with nil caches survives the removal prologue. -/
theorem RemovalEntry.noCache (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    : readLE j.mem (window 0 + 88) 8 = 0 := by
  have frame := invoke.frame step
  have fixed := route.fixed copy built back choice run entry
  have next := fixed.after (heap := j.mem) (fun _ _ read => frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  exact next.caches.1

/-- An entered checker retains the previous input, image and concrete link. -/
structure DispatchAt (j y d : State) : Prop where
  /-- The digest return and checker entry are on one execution. -/
  call : DispatchCall y d
  /-- The verifier, input slices and outer caller survive. -/
  upper : CheckUpper j.mem d.mem
  /-- All remaining code is mapped in that memory. -/
  images : DispatchImages d.mem
  /-- The checker has the caller's pushed link. -/
  link : readLE d.mem (d.regs 4) 8 = btcdAMD64BaseSigVerifierVerifyBase + 269

/-- The selected transaction supplies the nil cache, saved caller
and all required methods at the +269 call. -/
theorem SingleReturned.submitWith (returned : SingleReturned g y) (grant : SingleGrant scratch k g)
    (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i h bytes method j t u)
    (site : LegacySite m i method j)
    (nil : readLE j.mem (window 0 + 88) 8 = 0)
    (images : ∀ {heap}, Core.Heap.Preserved live old 296 m heap → DispatchImages heap) :
    ∃ d, DispatchAt j y d := by
  have upper := returned.upper grant req cut entry
  have kept := returned.kept grant req cut entry
  obtain ⟨d, call⟩ := returned.dispatch (images kept)
    ((upper _ _ (by decide) (by decide)).trans site.pointer)
    ((upper _ _ (by decide) (by decide)).trans site.engine)
    ((upper _ _ (by decide) (by decide)).trans nil)
  exact ⟨d, call, call.upper upper, images (kept.trans call.kept),
    call.pushed⟩

/-- The clear-flag signing result reaches the same linked cache check. -/
theorem SingleReturned.submit (returned : SingleReturned g y) (grant : SingleGrant scratch k g)
    (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h bytes method j t u)
    (site : LegacySite (verifierMemory body i input sig h) i method j)
    (nil : readLE j.mem (window 0 + 88) 8 = 0)
    (valid : i < body.inputs.val.length) (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ d, DispatchAt j y d :=
  returned.submitWith grant req cut entry site nil (fun keep =>
    dispatchImages valid fit unlock size keep)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
