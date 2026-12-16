import BtcLean.Impl.ISA.X86.VerifyDupPoolRuntime

/-!
  # A concrete x86-64 caller for one push and OP_DUP

  Install the selected scriptSig and the single spent opcode in
  the existing two-script layout. Both interpreter calls and the
  verifier share the fixed zero-flag register file and service.

  Checked claims:
  * Switch entry 39 is readable and the linked table remains live.
  * For any nonempty unlocking payload up to 520 bytes, the actual
    x86-64 return agrees with the independent scriptCheck result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (reader headers payload Earlier reader_fresh)
open Core.StackItems (withItems withRegion)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)

set_option maxRecDepth 32768

variable {s t u : State} {m : Memory} {buf old ptr : Word} {n : Nat}
  {keep : Word → Prop} {sig bytes : List UInt8}

open Core.SplitScript (src apart)

section

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Installing either script leaves the OP_DUP dispatch table
and its selected entry in the protected live region. -/
theorem tableFor (size : bytes.length ≤ 10000) :
    DupTable permissions live (Split.memory sig bytes) 0 sp low (registers 9) := by
  have loaded : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch (memory bytes) :=
    Segment.mappedWith (i := imageIndex coreAMD64EvalDispatchBase) (ordered size) rfl
  have same := Core.SplitScript.frame (memory bytes) sig
  refine ⟨same.mapped (apart (by decide +kernel)) loaded, ⟨held (by decide +kernel), ?_,
    ?_, fun _ => ?_⟩, readable (by decide)⟩
  all_goals exact separate (by decide) (by decide +kernel) (by decide +kernel)

end

/-- The two-script layout includes the linked dispatch table and
the OP_DUP entry is readable through both interpreter calls. -/
theorem table :
    DupTable permissions live (Split.memory sig [118]) 0 sp low (registers 9) :=
  tableFor (by decide)

/-- The selected unlocking item and the spent OP_DUP supply every
caller and service premise for the linked zero-flag x86-64 return.
The verifier reports success or EVAL_FALSE and releases both copies. -/
theorem agrees {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first : UInt8} {rest : List UInt8} {left : Script.Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520) :
    let m := Split.memory (first :: rest) [118]
    let ok := Script.scriptCheck .none coins i tx
    ∃ fresh ptr s array address t u,
      SplitPath permissions live respond 0 move sp low 0x6000 0xc0ffee registers .unknown m
        fresh ptr left.data s ∧
      DupPushed permissions live respond 0 move sp low 0x6000 (registers 9) fresh ptr
        array address left.data s t ∧
      CheckedTrace permissions t u ∧
      ThroughStack permissions live respond (0 + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, left.data), (address, left.data)] u
        (Returned registers live m sp low 0x6000 0x5000 ok
          (pushStatus (Script.castToBool left.data) ok)) := by
  have short := Core.SplitScript.single unlock limit
  have small : ([118] : List UInt8).length ≤ 10000 := by decide
  have srcAt : src.toNat = 0x2100 := rfl
  obtain ⟨ready, ret⟩ := Split.original (sig := first :: rest) small
  obtain ⟨env, text, image⟩ := Split.caller (sig := first :: rest) small
  have services := Split.supply (sig := first :: rest) small
  exact returns_dup ordered selected spent sig pk unlock nonempty limit
    (Split.context small) ready rfl ret rfl (Split.unlocking small short)
    (held (by omega)) (separate (by decide) (by omega)
      (.inr (le_trans (by omega : src.toNat + (first :: rest).length ≤ 0x3000) (by decide))))
    (readable (by omega)) (Split.locking small) (held (by decide))
    (separate (by decide) (by decide) (by decide))
    (held (by decide)) (separate (by decide) (by decide) (by decide))
    (readable (by decide)) (held (by decide +kernel)) env Split.guards (held (by decide))
    text image (Split.unlockLibrary services) (Split.unlockHeap services limit) table
    (runtime services nonempty limit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup
