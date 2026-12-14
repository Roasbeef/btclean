import BtcLean.Impl.ISA.X86.EngineWitnessVerifierScripts

/-!
  # The selected legacy transaction at the x86-64 verifier constructor

  Checked claims:
  * Every nested input, output and script byte remains available through
    the actual VM receiver, including the selected input at its original index.
  * Script one supplies this exact locking code, with no separator consumed.
  * The linked legacy verifier is mapped. Signature parsing has not run yet.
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

open RV64.EngineWitness (high low)
variable {body : TxBody} {input : TxIn}

/-- The three transaction regions are protected, outside the caller's stack. -/
theorem transactionKept (keep : Core.Heap.Preserved live old 296 m heap) :
    TxFixture.Kept m heap := by
  intro x region
  have frame : old.toNat = 0x7f38 := by decide
  unfold TxFixture.Region at region
  have held : RV64.Span live x 1 := by
    rcases region with before | after
    · exact low (by omega)
    exact high (by omega) (by omega)
  have gap : DisjointRead old 296 x 1 := separate (by decide) (by omega) (by omega)
  simpa [word] using keep.byte held gap (by decide : 0 < 1)

/-- The same body is visible through the transaction stored inside the VM.
Each of its eight words was copied from the preserved caller object. -/
theorem FromConstructor.moved (fixed : FromConstructor m i sig h heap)
    (caller : TxFixture.BodyAt heap 0x2000 i body) (kept : TxFixture.Kept m heap) :
    TxFixture.BodyAt heap (window 0 + 8) i body := by
  apply caller.moved
  intro j hj
  apply (fixed.transaction.2 j hj).trans
  symm
  apply kept.read
  intro k hk
  left
  interval_cases j <;> norm_num [word] <;> omega

/-- The checked constructor entry supplies the VM, both slices, the full
stripped transaction and the original locking code in the same memory. -/
structure VerifierContext (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (s v : State) : Prop where
  /-- The caller executed both pops and took the non-witness branch. -/
  call : BaseVerifier m i sig h signature key s v
  /-- The actual verifier receiver is the allocated engine. -/
  engine : v.regs 9 = window 0
  /-- Its transaction header references all the original records and scripts. -/
  transaction : TxFixture.BodyAt v.mem (v.regs 9 + 8) i body
  /-- The engine stores the original zero-based transaction input index. -/
  selected : readLE v.mem (v.regs 9 + 72) 8 = word i
  /-- The current script is the second element of the two-header array. -/
  current : readLE v.mem (v.regs 9 + 152) 8 = 1
  /-- The locking script starts at its first byte. -/
  separator : readLE v.mem (v.regs 9 + 168) 8 = 0
  /-- Both headers are in the original array. -/
  scripts : SliceAt v.mem (v.regs 9 + 128) (window 1) 2 2
  /-- The script selected by the caller points to the supplied locking code. -/
  header : SliceAt v.mem (window 1 + 24) 0x9000 25 25
  /-- All 25 script bytes agree with the selected P2PKH template. -/
  locking : ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
    v.mem (0x9000 + word j) = (Script.payToPubKeyHashScript h)[j].toBitVec
  /-- Both cache pointers are nil. -/
  caches : readLE v.mem (v.regs 9 + 88) 8 = 0 ∧ readLE v.mem (v.regs 9 + 96) 8 = 0
  /-- The six additional methods are executable at their original addresses. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old v.mem base bytes (UserSpan permissions.executable base bytes.size)

/-- The selected locking code and the transaction whose input supplied
both pushes reach the actual legacy verifier together. -/
theorem verifierTransaction (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v, VerifierContext m body i sig h signature key s v := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, images⟩ := verifierInstalled valid fit unlock size input
  apply CheckSigThroughIn.continueWith (baseVerifierIn valid fit unlock size same installed)
  rintro z s call _ _ ⟨v, run⟩
  have keep := transactionKept run.kept
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits keep
  obtain ⟨_, _, entered⟩ := run.path
  obtain ⟨array, _, locking, separator⟩ := run.fixed.scripts size
  refine ⟨v, run, entered.engine, ?_, ?_, ?_, ?_, ?_, locking, ?_, ?_,
    fun j idx => (verifierCode images j idx).after run.kept⟩
  · rw [entered.engine]
    exact run.fixed.moved tx keep
  · rw [entered.engine]
    exact run.fixed.transaction.1
  · rw [entered.engine]
    exact run.index call
  · rw [entered.engine]
    exact separator
  · rw [entered.engine]
    exact array
  · intro j hj
    have held : RV64.Span live 0x9000 25 := high (by decide) (by decide)
    have eq := run.kept.byte held (separate (by decide) (by decide) (by decide))
      (hj.trans_eq (keyHashLength size))
    exact eq.trans (SplitFixture.lockingIn installed _ hj)
  rw [entered.engine]
  exact run.fixed.caches

/-- For any block member under the weight limit, a matching commitment
takes the selected input and its stripped transaction to the verifier. -/
theorem verifierTransaction_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v, VerifierContext m tx.body i input.scriptSig.code.val h signature key s v :=
  verifierTransaction (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
