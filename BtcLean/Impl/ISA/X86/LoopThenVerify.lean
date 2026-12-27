import BtcLean.Impl.ISA.ThenVerify
import BtcLean.Impl.ISA.X86.AbstractLoop
import BtcLean.Impl.ISA.X86.LoopNested
import BtcLean.Impl.ISA.X86.ThenVerifyCode

/-!
  # An opcode function of btcd that ends with abstractVerify on x86-64

  Such a function calls the function of another opcode. If that returns nil, it
  calls abstractVerify with its own error code.

  Checked claims:
  * If the code between the calls is right and both functions keep to the
    contract of the loop, then the whole function does what its rule says.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (ScriptError)

variable {j : Job} {lib : Library} {op : UInt8} {base first code : Word} {img : Array (BitVec 8)}
  {rule : StackRule} {kind : ScriptError} {one two : Nat}

/-- The whole function does what its rule says. -/
theorem thenVerify_run (shape : Canonical j.p → ThenVerifyCode j.p base img first code)
    (known : ∀ I m, j.extra I m → Linked j.p I m (base, img)) (split : one + two ≤ j.fee)
    (call : StackRuns (j.pay one) lib first opcodeArgs op rule)
    (check : StackRuns (j.pay two) lib btcdAMD64AbstractVerifyBase (verifyArgs code) op
      verifyRule)
    (shorter : ∀ {data stack out}, rule data stack = .ok out → out.length ≤ stack.length) :
    StackRuns (j.under 56) lib base opcodeArgs op (thenVerify kind rule) := by
  rintro v s rfl e
  have g0 := e.given
  have user := e.user
  have shape := shape user
  have text0 := known _ _ g0.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text0 (by decide)
  have deep0 : j.need + 56 ≤ v.a.depth := g0.area.1
  have held := g0.frame.held
  have top0 := g0.area.2
  have base0 := e.run.stack
  have thread0 := e.run.thread
  have low := o.enter.canonical
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := ⟨48, 40⟩) (d := j.need + 8)
    o.enter (by change 48 + (j.need + 8) ≤ j.need + 56; omega) (by decide) o.owned o.holds
  refine .block (shape.opens text0 b.stage.kept (by omega) run) fun u ⟨m, k, at1, args⟩ => ?_
  have b1 := b.turn k
  have spent := b1.stage.finish o.enter (by change 48 ≤ j.need + 56; omega)
  have link := k.holds (48, 8, _) (.tail _ (.tail _ (.head _)))
  have saved := k.holds (56, 8, _) (.tail _ (.head _))
  have engine := k.holds (88, 8, _) (.head _)
  rw [base0] at spent low
  dsimp only at link saved engine
  rw [base0] at link saved engine
  rw [base0, thread0] at at1
  have read : UserSpan j.p.readable (v.a.sp - word 48) 96 :=
    user.read (held.low (k := 48) (n := 96) held.read (by omega) (by omega))
  have write : UserSpan j.p.writable (v.a.sp - word 48 - 8) 8 := by
    have := user.write (held.low (k := 56) (n := 8) held.write (by omega) (by omega))
    rwa [show v.a.sp - word 56 = v.a.sp - word 48 - 8 by rw [BitVec.sub_sub]; rfl] at this
  -- The engine is as it was before the prologue.
  have same : StackAfter ((j.under 56).pay 0) v s.mem (.ok v.st.stack) 0 m :=
    (g0.pay (Nat.zero_le _)).moved (r := some items) (n := 40) (cost := 0) o.stack
      (by rw [o.bytes]; rfl) (fun _ eq _ mem => Option.some.inj eq ▸ mem) (by decide) le_rfl
      ⟨⟨spent.grown, spent.kept⟩, rfl, b1.holds⟩
  obtain ⟨-, J, g1, up⟩ := same.chain (two := j.fee) g0 (by change 0 + j.fee ≤ j.fee; omega)
    g0.small
  have part : one ≤ j.fee ∧ two ≤ j.fee := by omega
  refine (nested_call (j := j.pay one) (k := 48) (v := v.renew v.st.stack J) (args := opcodeArgs)
    (fn := first) (rule := rule) (m := m) (g1.pay part.1) user at1 shape.canonical.1
    (by decide) rfl
    (by
      obtain ⟨a0, a3, a1, a7, a6⟩ := e.args
      exact ⟨(args 0 (by simp)).trans a0, (args 3 (by simp)).trans a3, (args 1 (by simp)).trans a1,
        (args 7 (by simp)).trans a7, (args 6 (by simp)).trans a6⟩) call).bind
    fun t ⟨run1, done1, keep1⟩ => ?_
  have text1 := known _ _ (done1.extra (g1.pay part.1))
  have link1 : readLE t.mem (v.a.sp - word 48 + word 48) 8 = readLE s.mem v.a.sp 8 :=
    (keep1 48 8 (by decide) (by decide)).trans link
  have back {w : State} (runs : Runs (readLE w.mem (v.a.sp - word 48 + word 48) 8)
      (v.a.sp - word 48 + word 56) v.g w) (eq : readLE w.mem (v.a.sp - word 48 + word 48) 8 =
        readLE s.mem v.a.sp 8) : Back s w := by
    unfold Back
    rw [base0, thread0, ← eq]
    rwa [show v.a.sp - word 48 + word 56 = v.a.sp + 8 by
      rw [show word 56 = word 48 + 8 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at runs
  cases eq : rule v.data.bytes v.st.stack with
  | error bad =>
    have fail : StackAfter _ (v.renew v.st.stack J) m (.error bad) (t.regs 0) t.mem := eq ▸ done1
    refine Served.block (shape.refuse text1.2.2 text1.1 read run1 (by rw [link1]; exact low) fail.2)
      fun w ⟨run, mem, ax⟩ => .done ⟨back (by rw [mem]; exact run) (by rw [mem]; exact link1), ?_⟩
    rw [thenVerify_error eq, ax, mem]
    exact up (StackAfter.paid (j := (j.under 56).pay j.fee) fail part.1)
  | ok out =>
  have good : StackAfter _ (v.renew v.st.stack J) m (.ok out) (t.regs 0) t.mem := eq ▸ done1
  obtain ⟨nil, K, g2, up2⟩ := StackAfter.chain (j := (j.under 56).pay j.fee) (one := one)
    (two := two) g1 good split ⟨le_trans (by have := shorter eq; dsimp only [Visit.renew]; omega)
      g0.small.1, g0.small.2.imp_left fun none => List.length_eq_zero_iff.mp (by
        have := shorter eq
        rw [none] at this
        exact Nat.le_zero.mp this)⟩
  refine Served.block (shape.verify text1.2.2 text1.1 read write run1 nil)
    fun w ⟨at2, w0, w3, w1⟩ => ?_
  refine (nested_call (j := j.pay two) (k := 48) (v := (v.renew v.st.stack J).renew out K)
    (args := verifyArgs code) (rule := verifyRule) (m := t.mem) g2 user at2 shape.canonical.2
    (by decide) rfl ⟨?_, ?_, w1⟩ check).bind fun y ⟨run2, done2, keep2⟩ => ?_
  · exact w0.trans (((keep1 56 8 (by decide) (by decide)).trans saved).trans e.args.1)
  · exact w3.trans (((keep1 88 8 (by decide) (by decide)).trans engine).trans e.args.2.2.2.2)
  have text2 := known _ _ (done2.extra g2)
  have link2 : readLE y.mem (v.a.sp - word 48 + word 48) 8 = readLE s.mem v.a.sp 8 :=
    (keep2 48 8 (by decide) (by decide)).trans link1
  refine Served.block (shape.leave text2.2.2 text2.1 read run2 (by rw [link2]; exact low))
    fun z ⟨run, mem, ax⟩ => .done ⟨back (by rw [mem]; exact run) (by rw [mem]; exact link2), ?_⟩
  rw [ax, mem]
  exact up (up2 (done2.same (thenVerify_ok eq)))

end BtcLean.Impl.ISA.X86.Loop
