import BtcLean.Impl.ISA.X86.VerifyUnlockEntry

/-!
  # The inherited main stack at the second x86-64 EvalScript call

  VerifyScript receives the return from the first interpreter and
  initializes a new execution record. The occupied vector, including
  its capacity and every prior payload, passes unchanged.

  Checked claims:
  * A nonempty scriptSig of up to 1,000 pushes reaches the second CALL.
  * Reading the stack top first agrees with independent script evaluation.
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

/-- VerifyScript is calling the locking interpreter. The live
stack, entry script and checked argument setup agree at this state. -/
structure LockStack (p : Permissions) (live : Word → Prop)
    (bias sp low fs canary data stop : Word) (r : Nat → Word) (m : Memory)
    (bytes : List UInt8) (array : Word) (count : Nat) (items : StackItems.Items)
    (s : State) : Prop where
  /-- The second CALL passes scriptPubKey and the occupied vector. -/
  call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s
  /-- The original caller arguments and saved frame survive. -/
  saved : Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m s
  /-- The P2SH backup path was skipped. -/
  bit : (readLE s.mem (sp + 1896#64) 4).truncate 32 = 0
  /-- The separate backup stack is empty. -/
  backup : Output.Header s.mem (sp + 2016) 0 0 0
  /-- Every slot retains its payload and allocation. -/
  main : MainStack p live s.mem sp array count items
  /-- The first interpreter preserved the protected caller ranges. -/
  frame : LockFrame p live low sp (r 9) m s.mem
  /-- The locking program starts at the supplied data pointer. -/
  program : Eval.Program p s.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
    (bias + coreAMD64VerifyScriptBase + 523) s.regs data stop bytes
  /-- The linked reader has the same protected backing bytes. -/
  inputs : Eval.Payload.Inputs p live s.mem s.regs (bias + coreAMD64EvalScriptBase)
    sp low fs (r 9) canary data bytes.length

/-- Executing a nonempty unlocking sequence reaches the locking
call with exactly the independent scriptSig evaluation stack. -/
theorem reachUnlockSequence {input : TxIn}
    (sig : input.scriptSig.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (small : (op :: tail).length ≤ 10000) (limit : tokens.length ≤ 1000)
    (entry : UnlockEntry p live remaining response bias move sp low fs canary src endSig
      data stop r f m input.scriptSig.code.val bytes tokens) :
    ∃ array count items t s,
      UnlockedSequence p live response bias move sp low fs canary src endSig
        r f m input.scriptSig.code.val array count items t ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok (items.map Prod.snd).reverse) ∧
      CheckedTrace p t s ∧ LockStack p live bias sp low fs canary data stop r m
        bytes array count items s := by
  rw [sig] at entry ⊢
  obtain ⟨array, count, items, t, first, order⟩ :=
    unlock_sequence seq small limit entry.ctx entry.warm entry.stack entry.off entry.unlock
      entry.sigObject.1 entry.sigObject.2 entry.sigBytes.1 entry.sigBytes.2.1
      entry.sigBytes.2.2 entry.reader entry.res entry.runtime
  have nonempty : items ≠ [] := by
    intro empty
    rw [empty, List.map_nil] at order
    exact List.cons_ne_nil _ _ (seq.nil_iff.mpr (List.map_eq_nil_iff.mp order.symm))
  obtain ⟨_, s, run, call, saved, bit, backup, stack, frame⟩ :=
    first.pass nonempty entry.ctx entry.off entry.res
  have now := frame.context entry.ctx entry.res entry.guards
  have pk := frame.locking entry.lock entry.pkObject.1 entry.pkObject.2 entry.pkBytes.1
    entry.pkBytes.2.1 entry.reader
  have prog := pk.forCall (s := s) now .refl (fun _ _ _ => rfl) call (.inr rfl)
    (now.exec.2 523 (by decide +kernel)).1
  refine ⟨array, count, items, t, s, first, order, ?_, run, call, saved, bit, backup, stack,
    frame, prog, frame.inputs call entry.ctx entry.res entry.lock entry.pkBytes.1
      entry.pkBytes.2.1 entry.pkBytes.2.2 entry.reader⟩
  intro flags checker
  rw [order]
  exact Spend.eval_pushSequence flags checker seq small limit

end BtcLean.Impl.ISA.X86.Verify
