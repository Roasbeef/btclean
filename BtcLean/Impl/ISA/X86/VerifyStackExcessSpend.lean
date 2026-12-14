import BtcLean.Impl.ISA.X86.VerifySequenceEntry
import BtcLean.Impl.ISA.X86.VerifyStackExcessRuntime

/-!
  # The x86-64 verifier return at stack depth 1,001

  The unlocking script is empty and the locking script has
  exactly 1,001 data pushes. The first excess push is legal
  in isolation. EvalScript reports a size error before the
  verifier can test the final payload or a witness.

  Checked claims:
  * The interpreter inserts every payload and returns false.
  * The verifier returns scriptCheck and status seven after all stack releases.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Payload

variable {bias data stop move : Word} {tokens : List Script.Token}
  {op : UInt8} {tail : List UInt8} {flags : Script.Flags} {wit : List (List UInt8)} {u : State}


/-- A complete sequence of 1,001 nonempty pushes fails with a
stack-size error on the selected input. The linked verifier
returns the same rejection as scriptCheck after releasing all
payloads and the entire allocation. -/
theorem returns_sequenceOverLimit {flags : Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens) (small : (op :: tail).length ≤ 10000)
    (depth : tokens.length = 1001)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (away : r 9 ≠ 0 → DisjointRead (low + 16) 120 (r 9) 4)
    (runtime : ExcessRuntime p live remaining response bias move sp low fs canary data stop
      r f m (op :: tail) tokens) :
    let ok := Script.scriptCheck flags coins i tx
    ∃ s t array capacity items,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      ExcessPushed p live response bias move sp low fs (r 9) data stop (op :: tail)
        array capacity items tokens s t ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array capacity items t
        (Returned r remaining m sp low fs ret ok 7) := by
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq small depth]
  obtain ⟨s, path, start, prog, env, empty, apart, object, policy, entry⟩ :=
    reachSequence (f := f) ctx warm stack off minimal unlock locking span gap read reader copy
      image suffix
  obtain ⟨t, array, count, items, made, release⟩ :=
    runtime.returned path start prog env empty apart object small policy seq depth entry
  exact ⟨s, t, array, count, items, path, made,
    suffix.finishExcess (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx stack link copy.depth away path start made.2.2 release⟩

end BtcLean.Impl.ISA.X86.Verify
