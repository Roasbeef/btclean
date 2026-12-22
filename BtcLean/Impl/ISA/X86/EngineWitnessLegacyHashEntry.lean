import BtcLean.Impl.ISA.X86.EngineWitnessLegacyBody

/-!
  # The linked legacy hash callee with the selected x86-64 transaction

  Checked claims:
  * The executed +101 call supplies the returned script, the real
    method byte and the selected transaction's complete body.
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

/-- All digest operands are those of the same removal run and input.
The callee is loaded and the actual caller link remains on its stack. -/
structure LegacyHashAt (m : Memory) (body : TxBody) (i : Nat) (h bytes : List UInt8)
    (method : UInt8) (j t u : State) : Prop where
  /-- The callee was reached by the linked call from the base method. -/
  call : LegacyHashCall i method t u
  /-- The selected stripped transaction starts at the supplied pointer. -/
  tx : TxFixture.BodyAt u.mem (u.regs 6) i body
  /-- The output count comes directly from that transaction. -/
  outputs : readLE u.mem (u.regs 6 + 40) 8 = word body.outputs.val.length
  /-- The script is the measured result of signature removal. -/
  program : ShaReply.argument u.mem (u.regs 0) (u.regs 3) = keyHashCode h bytes
  /-- The code extent and capacity remain bounded. -/
  extent : u.regs 0 = (if bytes = h then deletedPtr else 0x9000) ∧
    u.regs 3 = word (keyHashCode h bytes).length ∧ u.regs 1 = 25
  /-- The stack guard retains its actual value. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- The return link points to the next instruction of the base method. -/
  link : readLE u.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 101
  /-- All upper caller reads survive since removal entry. -/
  upper : RemovalUpper j.mem u.mem
  /-- The original external data and code remain protected. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- The actual hash method is mapped and executable. -/
  code : Loaded live old u.mem btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash
    (UserSpan permissions.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)

/-- The exact script and transaction reach the hash entry, without
assuming the digest or which hash branch will follow. -/
theorem RemovalResult.enterHashWith
    (result : RemovalResult h signature.data j s t)
    (invoke : RemovalEntry r x j) (site : LegacySite m i method j)
    (call : LegacyHashCall i method t u)
    (tx : TxFixture.BodyAt u.mem (window 0 + 8) i body) (size : h.length = 20) :
    LegacyHashAt m body i h signature.data method j t u := by
  have kept := result.kept.trans call.kept
  have upper := result.upper.trans call.upper
  refine ⟨call, by rw [call.args.2.1]; exact tx, ?_, call.scriptBytes result size,
    ⟨call.script.1.trans result.removed.result.1, call.script.2.1.trans result.removed.result.2.1,
      call.script.2.2.trans result.removed.result.2.2⟩, ?_, ?_, upper, site.kept.trans kept,
    (invoke.code 5 rfl).after kept⟩
  · rw [call.args.2.1]
    exact tx.outs.2.1
  · exact (kept _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide))).trans invoke.guard
  rw [call.mem, readLE_store64]

/-- The original clear-flag entry reaches the same checked legacy digest call. -/
theorem RemovalResult.enterHash (result : RemovalResult h signature.data j s t)
    (invoke : RemovalEntry r x j) (site : LegacySite (verifierMemory body i input sig h) i method j)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig) (unlock : PushSequence sig [signature, key])
    (size : h.length = 20) :
    ∃ u, LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u := by
  obtain ⟨u, call⟩ := result.hashCall site
  have kept := result.kept.trans call.kept
  have upper := result.upper.trans call.upper
  have tx := site.bodyAt upper kept bounds selected script unlock size
  exact ⟨u, result.enterHashWith invoke site call tx size⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
