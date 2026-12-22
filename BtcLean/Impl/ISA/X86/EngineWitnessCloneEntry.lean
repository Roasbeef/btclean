import BtcLean.Impl.ISA.Spend.TxBuffers
import BtcLean.Impl.ISA.X86.EngineWitnessCloneBody

/-!
  # Entering the transaction copy with the signing state

  Checked claims:
  * The copy helper receives the selected transaction, while its caller
    retains the program and method. All allocation ranges fit.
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

variable {code : List UInt8} {pos : Nat}

/-- The linked copy receives the original input index and transaction
context under the old permission map. -/
structure CloneAt (body : TxBody) (i : Nat) (method : UInt8)
    (ptr : Word) (code : List UInt8) (t a : State) : Prop where
  /-- The checked call from the signing routine. -/
  call : CloneCall t a
  /-- The supplied pointer reaches the complete transaction. -/
  tx : TxFixture.BodyAt a.mem (a.regs 0) i body
  /-- All signing data above the nested frame remains in place. -/
  slots : CloneSlots ptr code.length i method a.mem
  /-- The filtered script is intact in caller storage. -/
  program : ∀ j (hj : j < code.length), a.mem (ptr + word j) = code[j].toBitVec
  /-- The caller pushes the link immediately before the copy frame. -/
  link : readLE a.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 148
  /-- The current thread still has its original stack guard. -/
  guard : readLE a.mem (0x6000 + 16) 8 = 0x7000
  /-- The Go write barrier remains disabled. -/
  disabled : readLE a.mem btcdAMD64Barrier 4 = 0
  /-- The complete copy method is available at the target. -/
  clone : Loaded live old a.mem btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx
    (UserSpan permissions.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
  /-- The allocation requests use the mapped runtime entry. -/
  alloc : Loaded live old a.mem btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)
  /-- The caller image remains installed. -/
  signing : Loaded live old a.mem btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash
    (UserSpan permissions.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
  /-- Each fresh allocation will fit after its actual request. -/
  space : TxCopy.Buffers permissions body

/-- The installed signing layout reaches the transaction clone on the selected body. -/
theorem StripReturned.enterCloneOfLayout {source : Memory} (exit : StripReturned (u.regs 0)
    (keyHashCode h signature.data) v t) (cut : SigningCut u v 107)
    (entry : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h) :
    ∃ a, CloneAt body i method (u.regs 0) (keyHashCode h signature.data) t a := by
  obtain ⟨a, call⟩ := exit.clone cut entry
  have tx := call.bodyAtOfLayout exit cut entry selected script layout
  have base := layout.digest
  have image := signingCode base (signingInstalledIn layout.verifier)
  have keep := call.kept exit cut
  have all := entry.kept.trans keep
  have alloc := DigestLayout.codeIn (a := btcdAMD64MakeSliceBase) (bytes := btcdAMD64MakeSlice)
    base 15 rfl (by decide +kernel)
  refine ⟨a, call, tx, call.slots exit cut entry, ?_, ?_, ?_, ?_,
    image.clone.after all, alloc.after all, entry.code.after keep, ?_⟩
  · intro k hk
    exact (call.frame.byte (by
      rw [entry.extent.1]
      have bound := exit.view.size.2
      split <;> exact separate (by decide) (by
        exact Nat.add_le_add_left bound _ |>.trans (by decide)) (.inl (by decide))) hk).trans
        (exit.view.contents k hk)
  · rw [call.mem, readLE_store64]
  · exact (keep _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide))).trans entry.guard
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), exit.view.disabled]
  refine ⟨?_, tx.limits⟩
  intro x hx
  change x.toNat < 0x4100000
  simp only [permissions, RV64.EngineWitness.permissions] at hx
  omega

/-- The real transaction, code and original heap layout supply the
callee's data and initial space before any allocation reply. -/
theorem StripReturned.enterClone (exit : StripReturned (u.regs 0)
    (keyHashCode h signature.data) v t) (cut : SigningCut u v 107)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ a, CloneAt body i method (u.regs 0) (keyHashCode h signature.data) t a := by
  exact StripReturned.enterCloneOfLayout exit cut entry selected script
    (.fixture entry.tx unlock size input)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
