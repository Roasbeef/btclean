import BtcLean.Impl.ISA.X86.EngineWitnessLegacyHashCall

/-!
  # The original transaction at the x86-64 signing call

  Checked claims:
  * The live caller and eight copied words identify the input and
    output tables after the removal returns and the new call.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- Upper-interval preservation composes without changing either bound. -/
theorem RemovalUpper.trans (before : RemovalUpper left m) (after : RemovalUpper m heap) :
    RemovalUpper left heap := fun _ _ lo hi => (after _ _ lo hi).trans (before _ _ lo hi)

/-- The pushed link misses every protected script and transaction byte. -/
theorem LegacyHashCall.kept (call : LegacyHashCall i method t u) :
    Core.Heap.Preserved live old 296 t.mem u.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

/-- Agreement on the external transaction and the upper caller words
preserves the full body rooted at the engine's transaction header. -/
theorem LegacySite.bodyAt
    (site : LegacySite (verifierMemory body i input sig h) i method j)
    (upper : RemovalUpper j.mem heap) (kept : Core.Heap.Preserved live old 296 j.mem heap)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig) (unlock : PushSequence sig [signature, key])
    (size : h.length = 20) : TxFixture.BodyAt heap (window 0 + 8) i body := by
  have hold := transactionKept (site.kept.trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  apply tx.moved
  intro k hk
  refine Eq.trans ?_ ((site.words k hk).trans ?_)
  · apply upper <;> interval_cases k <;> decide
  symm
  apply hold.read
  intro n hn
  left
  interval_cases k <;> norm_num [word] <;> omega

/-- The returned script lies entirely outside the new call's pushed
link for both actual pointer choices. -/
theorem LegacyHashCall.scriptBytes (call : LegacyHashCall i method t u)
    (result : RemovalResult h bytes j s t) (size : h.length = 20) :
    ShaReply.argument u.mem (u.regs 0) (u.regs 3) = keyHashCode h bytes := by
  rw [call.script.1, call.script.2.1]
  refine Eq.trans ?_ result.removed.program
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext n
  have bound : (t.regs 3).toNat ≤ 25 := by
    rw [result.removed.result.2.1, keyHashCode]
    split
    · decide
    rw [keyHashLength size]; decide
  have gap : DisjointRead removalSP 8 (t.regs 0) 25 := by
    rw [result.removed.result.1]
    split <;> exact separate (by decide) (by decide) (by decide)
  rw [call.frame.byte gap (n.isLt.trans_le bound)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
