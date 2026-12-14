import BtcLean.Impl.ISA.X86.VerifySequenceEntry
import BtcLean.Impl.ISA.X86.VerifySequenceRuntime
import BtcLean.Impl.ISA.X86.EvalPayloadSequence

/-!
  # The x86-64 verifier return for a push sequence

  The unlocking script is empty. The locking script consists of
  nonempty pushes of at most 520 bytes, within both the script-size
  and stack-depth limits. MINIMALDATA is off. The interpreter and
  the final verifier use one responder at their reached calls.

  Checked claims:
  * The interpreter leaves exactly the selected pushes in order.
  * The linked verifier returns scriptCheck after all releases.
  * A supplied status slot distinguishes false data from unexpected witness.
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

/-- A selected input with an empty unlocking script and a nonempty
locking sequence of legal pushes returns the independent verdict.
The verifier reports 2 for a false top, 42 for an unexpected witness
on a true top, and 0 for success when a status was requested. -/
theorem returns_sequence {flags : Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens) (small : (op :: tail).length ≤ 10000)
    (limit : tokens.length ≤ 1000)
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
    (runtime : SequenceRuntime p live remaining response bias move sp low fs canary data stop
      r f m (op :: tail) tokens) :
    let ok := Script.scriptCheck flags coins i tx
    ∃ s t u array capacity items,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      SequencePushed p live response bias move sp low fs (r 9) data stop (op :: tail)
        array capacity items tokens s t ∧
      CheckedTrace p t u ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array capacity items u
        (Returned r remaining m sp low fs ret ok (pushStatus (Spend.pushTruth tokens) ok)) := by
  rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq small limit]
  have legacy (enabled empty : Bool) : (!(enabled && !empty)) = (!enabled || empty) := by
    cases enabled <;> cases empty <;> rfl
  rw [legacy]
  obtain ⟨s, path, start, prog, env, empty, apart, object, policy, entry⟩ :=
    reachSequence (f := f) ctx warm stack off minimal unlock locking span gap read reader copy
      image suffix
  have run := Eval.Payload.returns_sequence (f := s.flags) prog env empty apart object small
    policy seq limit (runtime s path start.1).1
  dsimp only at run
  rw [entry] at run
  obtain ⟨t, array, count, items, made, release⟩ := runtime.returned path start run
  obtain ⟨u, choose, final⟩ :=
    suffix.finishSequence (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩) seq small
      ctx stack link copy.depth locking span gap read path start made.2.1 made.2.2 release
  exact ⟨s, t, u, array, count, items, path, made, choose, final⟩

end BtcLean.Impl.ISA.X86.Verify
