import BtcLean.Impl.ISA.X86.VerifyStackTest
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSuccess
import BtcLean.Impl.ISA.X86.VerifyPushTemplates
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The x86-64 top test for a sequence of pushes

  The interpreter records the payloads in execution order. The
  verifier scans the last occupied header, whose data agrees with
  the first item of the independent evaluator's reversed stack.

  Checked claims:
  * A successful locking call yields a nonempty owned stack.
  * The checked scan agrees with the independent sequence truth value.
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

/-- The successful call and exact sequence of represented payloads
provide the outer header, a nonempty prefix and all allocations. -/
theorem sequenceStack
    (seq : Spend.PushSequence (op :: tail) tokens)
    (values : items.map Prod.snd = tokens.map Script.Token.data)
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Sequence.Success p live s.regs sp low fs (r 9) (base + 523) array capacity items
      s.mem t) : MainStack p live t.mem sp array capacity items := by
  obtain ⟨_, _, _, _, header, fits, stored, _⟩ := done
  rw [call.2.2.2.2.2.1] at header
  refine ⟨?_, fits, header, stored⟩
  intro empty
  rw [empty] at values
  have none : tokens = [] := by simpa using values.symm
  exact List.cons_ne_nil _ _ (seq.nil_iff.mpr none)

/-- The machine's two end-relative loads and byte scan test the
same final token as the independent sequence evaluator. -/
theorem MainStack.sequenceTruth
    (h : MainStack p live m sp array capacity items)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (values : items.map Prod.snd = tokens.map Script.Token.data)
    (mapped : Mapped base truthCode m)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624)
    (status : r 15 = err) (ok : r 0 = 1)
    (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩
      (TopChoice base sp fs err array (stackEnd array items) m (Spend.pushTruth tokens)) := by
  generalize rev : items.reverse = reversed
  obtain _ | ⟨⟨address, bytes⟩, earlier⟩ := reversed
  · exact (h.nonempty (by simpa using congrArg List.reverse rev)).elim
  have eq : items = earlier.reverse ++ [(address, bytes)] := by
    simpa using congrArg List.reverse rev
  subst items
  have member : bytes ∈ tokens.map Script.Token.data := by rw [← values]; simp
  obtain ⟨token, belongs, rfl⟩ := List.mem_map.mp member
  have truth : Spend.pushTruth tokens = Script.castToBool token.data := by
    simp [Spend.pushTruth, ← values]
  rw [truth]
  exact h.test mapped read write top bp status ok (seq.bounds token belongs).2 ex

/-- At the actual interpreter return, the restored caller registers
and represented main stack lead to the independent truth branch. -/
theorem testSequence
    (h : MainStack p live t.mem sp array capacity items)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (values : items.map Prod.snd = tokens.map Script.Token.data)
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Sequence.Success p live s.regs sp low fs (r 9) (base + 523) array capacity items
      s.mem t)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped base truthCode t.mem) (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p t (TopChoice base sp fs (r 9) array (stackEnd array items)
      t.mem (Spend.pushTruth tokens)) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, _⟩ := call
  obtain ⟨ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩, ok, _⟩ := done
  dsimp only at ret thread rsp rbp errReg ok mapped h ⊢
  subst pc seg
  rw [top, BitVec.add_assoc] at rsp
  exact h.sequenceTruth seq values mapped read write rsp (rbp.trans bp) (errReg.trans status)
    ok ex

end BtcLean.Impl.ISA.X86.Verify
