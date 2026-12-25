import BtcLean.Impl.ISA.X86.ExecuteKeyAgree
import BtcLean.Impl.ISA.X86.OpCheckSigCaller
import BtcLean.Impl.ISA.X86.OpCheckSigExecute

/-!
  # btcd on x86-64 agrees with Script for key scripts

  The locking script pushes one key and runs OP_CHECKSIG. This includes P2PK
  outputs. The unlocking script consists of nonempty data pushes.

  Checked claims:
  * NewEngine returns an engine, and every run of Execute returns.
  * Execute returns nil exactly if the Script rule accepts the spend.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {depth e fee shaFee checkFee askFee : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra : Word} {i count : Nat} {sigBytes pk : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {prior : List Script.Token} {sig key : Script.Token}

/-- The opcode returns the answer of the Script rule, so the entry meets the
conditions of Execute. -/
theorem KeyEntry.known
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length}
    (h : KeyEntry p live respond H depth e fee shaFee checkFee askFee m r f old fs ra (pk := pk)
      at_ flags ctx prior sig key)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (many : prior.length + 2 ≤ 1000) :
    Execute.KeyEntry p live respond m r f old fs ra (pk := pk) at_ flags
      (checkSigAnswer flags ctx .base pk sig.data key.data) prior sig key where
  toKeyCaller := h.toKeyCaller
  later vm pair main alt s ret := by
    obtain ⟨outside, deep, gap, calls⟩ := h.later vm pair main alt s ret
    have clear := (objectsClear ret fun a b t via =>
      (h.apart a b t via).imp ClearAt.clear ClearAt.clear).1
    obtain ⟨-, -, -, -, success⟩ := ret
    exact ⟨outside, deep, gap, calls.runs success clear outside h.unlocking h.locking unlock
      lock many h.size h.mask h.nocache (index ▸ at_.index) valid h.spans h.sized h.body h.place
      h.opcode h.calls h.steady h.deep⟩

/-- btcd's NewEngine and Execute on x86-64 agree with the Script rule on every
spend of a key script by nonempty data pushes. -/
theorem agree_keyScript {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length}
    (h : KeyEntry p live respond H depth e fee shaFee checkFee askFee m r f old fs ra (pk := pk)
      at_ flags ⟨coins.map Coin.output, i, tx⟩ prior sig key)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sigBytes) (right : coin.output.scriptPubKey.code.val = pk)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : sigBytes.length ≤ 10000) (depth : prior.length ≤ 900) :
    ∃ vm pair main alt s, NewEngine.Returned p live respond old fs vm pair main alt r f m at_.script
        (word sigBytes.length) at_.cap s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 4 = old + 208 ∧
        (t.regs 0 == 0) = scriptCheck flags coins i tx) (invoke s ra) :=
  agree_keyScript_of_runs
    (h.known rfl (List.getElem?_eq_some_iff.mp selected).1 unlock lock (by omega)) ordered selected
    spent left right allowed unlock lock small depth

end BtcLean.Impl.ISA.X86.OpCheckSig
