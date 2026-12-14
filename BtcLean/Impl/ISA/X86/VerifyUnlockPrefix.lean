import BtcLean.Impl.ISA.X86.VerifyUnlockDup

/-!
  # From a push sequence to the x86-64 locking OP_DUP

  The first call evaluates the complete scriptSig. The second call
  reads the first opcode from the spent script and stops on entry to
  its handler, before executing the duplication itself.

  Checked claims:
  * The dispatched state retains the caller's CHECKSIG inputs.
  * Every stack item at +6656 matches scriptSig evaluation.
  * The unread tail starts one byte into scriptPubKey.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {src endSig : Word} {op : UInt8} {tail program : List UInt8}
  {tokens : List Script.Token} {items : StackItems.Items} {count : Nat}

/-- The checked first call and RET, second CALL and dispatch all
refer to the same locking entry state and inherited allocations. -/
def DupPrefix (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary src endSig data stop : Word) (r : Nat → Word)
    (f : Flags) (m : Memory) (program tail : List UInt8) (array : Word)
    (count : Nat) (items : StackItems.Items) (v : State) : Prop :=
  ∃ t s,
    UnlockedSequence p live response bias move sp low fs canary src endSig
      r f m program array count items t ∧
    CheckedTrace p t s ∧ LockStack p live bias sp low fs canary data stop r m
      (118 :: tail) array count items s ∧
    CheckedTrace p s v ∧
    Eval.Dup.AtCursor p s.mem s.regs (bias + coreAMD64EvalScriptBase) sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) (data + 1) stop v ∧
    (Eval.Dup.LoopData s.regs v.mem sp ∧ Eval.InputSlots v.mem sp data (s.regs 1) s.regs) ∧
    MainStack p live v.mem sp array count items ∧
    ScriptRange v.mem (data + 1) stop tail

/-- With a push-only scriptSig of nonempty data pushes and a locking
script starting with OP_DUP, the linked verifier reaches the dispatch
target with all items in order and the remaining script intact. -/
theorem reachDupPrefix {input : TxIn} {coin : Coin} {rest : List UInt8}
    (sig : input.scriptSig.code.val = op :: tail)
    (pk : coin.output.scriptPubKey.code.val = 118 :: rest)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (small : (op :: tail).length ≤ 10000) (limit : tokens.length ≤ 1000)
    (size : (118 :: rest).length ≤ 10000)
    (entry : UnlockEntry p live remaining response bias move sp low fs canary src endSig
      data stop r f m input.scriptSig.code.val coin.output.scriptPubKey.code.val tokens)
    (table : DupTable p live m bias sp low (r 9)) :
    ∃ array count items v,
      DupPrefix p live response bias move sp low fs canary src endSig data stop
        r f m input.scriptSig.code.val rest array count items v ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      ∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok (items.map Prod.snd).reverse := by
  rw [pk] at entry
  obtain ⟨array, count, items, t, s, first, order, eval, run, lock⟩ :=
    reachUnlockSequence sig seq small limit entry
  obtain ⟨_, v, trace, post⟩ :=
    lock.dup entry.res.frame entry.scratch entry.ctx.status size table true
  exact ⟨array, count, items, v, ⟨t, s, first, run, lock, trace, post⟩, order, eval⟩

end BtcLean.Impl.ISA.X86.Verify
