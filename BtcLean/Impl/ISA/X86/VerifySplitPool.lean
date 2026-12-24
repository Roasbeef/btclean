import BtcLean.Impl.ISA.X86.VerifySplitPoolRuntime
import BtcLean.Impl.ISA.X86.VerifySplitPoolScripts
import BtcLean.Impl.ISA.X86.VerifySplitSpend

/-!
  # Concrete checked x86-64 Core spends across the script boundary

  The caller uses the actual selected scriptSig and spent output
  script. Both have one nonempty push. The linked code runs with
  zero flags and a single deterministic allocation, copy and delete
  service. The service has no access to a precomputed verdict.

  Checked claims:
  * The input and coin alone determine both represented scripts.
  * The two linked interpreter returns, top test and destructor
    lead to the independent scriptCheck result at the caller RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SplitScript (src install apart)
open BtcLean.Impl.ISA.Core.SequencePool (reader headers payload Earlier reader_fresh)
open VerifyWitness (sp low)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {m : Memory} {buf old ptr stop : Word} {n : Nat}
  {sig pk bytes : List UInt8} {token : Script.Token}

/-- With zero flags and one nonempty data push of at most 520 bytes
on each side, the concrete caller returns the selected scriptCheck
result and reports success or EVAL_FALSE after releasing both items. -/
theorem agrees {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first op : UInt8} {rest tail : List UInt8} {left : Script.Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    let m := memory (first :: rest) (op :: tail)
    let ok := Script.scriptCheck .none coins i tx
    ∃ fresh ptr s array address t u,
      SplitPath permissions live respond 0 move sp low 0x6000 0xc0ffee registers .unknown m
        fresh ptr left.data s ∧
      SplitPushed permissions live respond 0 move sp low 0x6000 (registers 9) fresh ptr
        array address left.data token.data s t ∧
      CheckedTrace permissions t u ∧
      ThroughStack permissions live respond (0 + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, left.data), (address, token.data)] u
        (Returned registers live m sp low 0x6000 0x5000 ok
          (pushStatus (Script.castToBool token.data) ok)) := by
  have short := Core.SplitScript.single unlock limit
  have small := Spend.payloadLength lock bound
  have srcAt : src.toNat = 0x2100 := rfl
  have pkAt : data.toNat = 0x10000 := rfl
  obtain ⟨ready, ret⟩ := original (sig := first :: rest) small
  obtain ⟨env, text, image⟩ := caller (sig := first :: rest) small
  have services := supply (sig := first :: rest) small
  exact returns_splitPush ordered selected spent sig pk unlock nonempty limit lock pos bound
    (context small) ready rfl ret rfl (unlocking small short)
    (held (by omega)) (separate (by decide) (by omega)
      (.inr (le_trans (by omega : src.toNat + (first :: rest).length ≤ 0x3000) (by decide))))
    (readable (by omega)) (locking small) (held (by decide))
    (separate (by decide) (by decide) (by decide))
    (held (by omega)) (separate (by decide) (by omega)
      (.inr (by change 0x10000 + _ ≤ 0x27538; omega)))
    (readable (by omega)) (held (by decide +kernel)) env guards (held (by decide))
    text image (unlockLibrary services) (unlockHeap services limit) (runtime services limit bound)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Split
