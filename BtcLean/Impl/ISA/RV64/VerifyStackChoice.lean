import BtcLean.Impl.ISA.RV64.VerifyStackTest
import BtcLean.Impl.ISA.RV64.VerifyStackOutcome
import BtcLean.Impl.ISA.RV64.VerifyPushReturn
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The last locking push at the RV64 verifier branch

  EvalScript stores elements in push order. The specification
  tests the head of the reversed payload list. Identify that
  item from the concrete headers before using the truth scan.

  Checked claims:
  * The actual return registers and chronological payload list
    determine the branch reached by the verifier.
  * The loop does not need to predict the truth of any payload.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {program : List UInt8} {tokens : List Script.Token} {u : State}

/-- The occupied suffix ends in a bounded push whose Script Boolean
cast is the truth value of the full sequence. -/
theorem MainStack.lastPush (view : MainStack p live m sp array capacity items)
    (seq : Spend.PushSequence program tokens)
    (order : items.map Prod.snd = tokens.map Script.Token.data) :
    ∃ prev ptr bytes, items = prev ++ [(ptr, bytes)] ∧ bytes.length ≤ 520 ∧
      Spend.pushTruth tokens = Script.castToBool bytes := by
  obtain ⟨prev, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast view.nonempty)
  generalize items.getLast view.nonempty = item at eq
  obtain ⟨ptr, bytes⟩ := item
  rw [eq] at order
  have member : bytes ∈ tokens.map Script.Token.data := by rw [← order]; simp
  obtain ⟨token, mem, rfl⟩ := List.mem_map.mp member
  exact ⟨prev, ptr, _, eq, (seq.bounds token mem).2, by simp [Spend.pushTruth, ← order]⟩

/-- After a successful interpreter call the verifier scans the final
slot and reaches the branch selected by the independent evaluator. -/
theorem MainStack.choice (view : MainStack p live t.mem sp array capacity items)
    (seq : Spend.PushSequence program tokens)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (ret : t.pc = s.regs 1) (restored : GetOp.Restored s.regs t.regs) (ok : t.regs 10 = 1)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (TopChoice base sp guard r s.regs t.mem (Spend.pushTruth tokens)) := by
  obtain ⟨prev, ptr, bytes, rfl, bound, truth⟩ := view.lastPush seq order
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨_, link, _, _, _, _, _, _, _, _, args⟩ := call
  dsimp only at ret restored ok view mapped
  rw [link] at ret
  subst pc
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have kept : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  obtain ⟨u, path, site, same, intact, yes, witness, stack⟩ :=
    view.test mapped access aligned kept ok bound ex
  rw [truth]
  exact ⟨u, path, site, same, intact, yes, witness.trans s2, stack.trans s10⟩

end BtcLean.Impl.ISA.RV64.Verify
