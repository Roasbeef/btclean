import BtcLean.Impl.ISA.RV64.LoopCalls
import BtcLean.Impl.ISA.RV64.LoopNested
import BtcLean.Impl.ISA.RV64.ThenVerifyCode
import BtcLean.Impl.ISA.ThenVerify

/-!
  # An opcode function of btcd that ends with abstractVerify on RV64

  Such a function calls the function of another opcode. If that returns nil, it
  calls abstractVerify with its own error code.

  Checked claims:
  * If the code between the calls is right and both functions keep to the
    contract of the loop, then the whole function does what its rule says.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (ScriptError)

variable {j : Job} {lib : Library} {op : UInt8} {base first code : Word} {img : Array (BitVec 8)}
  {rule : StackRule} {kind : ScriptError} {one two : Nat}

/-- The whole function does what its rule says. -/
theorem thenVerify_run
    (shape : TextAccess j.p base img.size → ThenVerifyCode j.p base img first code)
    (known : ∀ I m, j.extra I m → Linked j.p I m (base, img)) (split : one + two ≤ j.fee)
    (call : StackRuns (j.pay one) lib first opcodeArgs op rule)
    (check : StackRuns (j.pay two) lib btcdRV64AbstractVerifyBase (verifyArgs code) op
      verifyRule)
    (shorter : ∀ {data stack out}, rule data stack = .ok out → out.length ≤ stack.length) :
    StackRuns (j.under 48) lib base opcodeArgs op (thenVerify kind rule) := by
  rintro v ⟨pc, r, m⟩ rfl ⟨at_, even, stack, thread, ⟨rec, ptr, len, cap, vm⟩, given⟩
  obtain rfl : base = pc := at_.symm
  dsimp only at even stack thread rec ptr len cap vm given
  have text0 := known _ _ given.extra
  have shape := shape text0.1
  have deep : j.need + 48 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have f := given.frame
  have floor := f.held.deep
  have frame := f.callee (k := 48) (d := 0) (top := 96) (by omega) (by omega) rfl
  have up : v.a.sp = v.a.sp - word 48 + word 48 := (BitVec.sub_add_cancel _ _).symm
  have align : (v.a.sp - word 48).toNat % 8 = 0 := frame.aligned
  have read : Span j.p.readable (v.a.sp - word 48) 96 :=
    f.held.low f.held.read (by omega) (by omega)
  refine Served.block (shape.opens (f := v.a.sp - word 48) text0.2.2 (stack.trans up)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, ← up]; have := f.bound; omega) read
    (f.held.low f.held.write (by omega) (by omega)) align)
    fun ⟨_, r1, m1⟩ ⟨pc1, back1, sp1, g1, args1, mem1⟩ => ?_
  dsimp only at pc1 back1 sp1 g1 args1 mem1
  have writes : Changes [(v.a.sp - word 48, 48), slots v.a.sp] m m1 := by
    have h := Segwit.puts_changes (m := m) (sp := v.a.sp - word 48) (parts := [(0, 48), (56, 40)])
      (l := [(0, 8, r 1), (0, 8, r 1), (64, 8, r 11), (56, 8, r 10), (88, 8, r 14)]) rfl
    simp only [List.map_cons, List.map_nil] at h
    rw [mem1]
    rwa [show v.a.sp - word 48 + word 0 = v.a.sp - word 48 from BitVec.add_zero _,
      show v.a.sp - word 48 + word 56 = v.a.sp + word 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h
  have stored (off : Nat) (w : Word) (seen : Segwit.look off [(0, 8, r 1), (0, 8, r 1),
      (64, 8, r 11), (56, 8, r 10), (88, 8, r 14)] none = some w) :
      readLE m1 (v.a.sp - word 48 + word off) 8 = w := by
    rw [mem1]
    exact Segwit.puts_new seen
  have link1 : readLE m1 (v.a.sp - word 48) 8 = r 1 := by
    have := stored 0 _ rfl
    rwa [show v.a.sp - word 48 + word 0 = v.a.sp - word 48 from BitVec.add_zero _] at this
  have rec1 : readLE m1 (v.a.sp - word 48 + word 56) 8 = record btcdRV64OpcodesBase v.op :=
    (stored 56 _ rfl).trans rec
  have vm1 : readLE m1 (v.a.sp - word 48 + word 88) 8 = j.pl.vm := (stored 88 _ rfl).trans vm
  have part : one ≤ j.fee ∧ two ≤ j.fee := by omega
  have low := given.pay (one := one) part.1
  refine (nested_call (j := j.pay one) (args := opcodeArgs) (rule := rule) low pc1
    (by dsimp only; rw [back1]; exact shape.even.1) sp1 (g1.trans thread) writes le_rfl rfl
    (by
      simp only [List.forall_mem_cons] at args1
      obtain ⟨a10, a11, a12, a13, a14, -⟩ := args1
      exact ⟨a10.trans rec, a11.trans ptr, a12.trans len, a13.trans cap, a14.trans vm⟩)
    call).bind fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, done2, link2, keep2⟩ => ?_
  dsimp only at pc2 sp2 g2 done2 link2 keep2
  rw [back1] at pc2
  subst pc2
  rw [sp1] at sp2
  replace g2 := g2.trans (g1.trans thread)
  replace link2 := link2.trans link1
  have text2 := (known _ _ (done2.extra low)).2.2
  have close {t : State} {link : Word} (same : link = r 1)
      (left : t.pc = link ∧ t.regs 2 = v.a.sp - word 48 + word 48 ∧ t.regs 27 = v.g) :
      Back ⟨base, r, m⟩ t :=
    ⟨left.1.trans same, left.2.1.trans (up.symm.trans stack.symm), left.2.2.trans thread.symm⟩
  cases eq : rule v.data.bytes v.st.stack with
  | error bad =>
    have fail : StackAfter _ v m (.error bad) (r2 10) m2 := eq ▸ done2
    refine Served.block (shape.refuse text2 sp2 fail.2 (by rw [link2]; exact even) read align)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, err3, mem3⟩ => .done ?_
    dsimp only at pc3 sp3 g3 err3 mem3
    refine ⟨close link2 ⟨pc3, sp3, g3.trans g2⟩, ?_⟩
    dsimp only
    rw [thenVerify_error eq, err3, mem3]
    exact StackAfter.paid (j := j.under 48) fail part.1
  | ok out =>
  have good : StackAfter _ v m (.ok out) (r2 10) m2 := eq ▸ done2
  have fewer := shorter eq
  have roomy : Roomy j.pl { v.st with stack := out } v.op := by
    refine ⟨?_, given.small.2.imp_left fun none => ?_⟩
    · exact (Nat.add_le_add_right (Nat.add_le_add_right fewer _) _).trans given.small.1
    rw [none] at fewer
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp fewer)
  obtain ⟨nil, J, given2, up2⟩ := StackAfter.chain (j := j.under 48) (one := one) (two := two)
    given good split roomy
  refine Served.block (shape.verify text2 sp2 nil read align)
    fun ⟨_, r3, m3⟩ ⟨pc3, back3, sp3, g3, a10, a11, a12, mem3⟩ => ?_
  dsimp only at pc3 back3 sp3 g3 a10 a11 a12 mem3
  subst mem3
  refine (nested_call (j := j.pay two) (v := v.renew out J) (args := verifyArgs code)
    (rule := verifyRule) given2 pc3 (by dsimp only; rw [back3]; exact shape.even.2) sp3
    (g3.trans g2) .refl le_rfl rfl ⟨?_, ?_, a12⟩ check).bind
    fun ⟨_, r4, m4⟩ ⟨⟨pc4, sp4, g4⟩, done4, link4, _⟩ => ?_
  · exact a10.trans ((keep2 56 8 (by decide) (by decide)).trans rec1)
  · exact a11.trans ((keep2 88 8 (by decide) (by decide)).trans vm1)
  dsimp only at pc4 sp4 g4 done4 link4
  rw [back3] at pc4
  subst pc4
  rw [sp3] at sp4
  replace link4 : readLE m4 (v.a.sp - word 48) 8 = r 1 := link4.trans link2
  have text4 := (known _ _ (done4.extra given2)).2.2
  refine Served.block (shape.leave text4 sp4 (by rw [link4]; exact even) read align)
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, err5, mem5⟩ => .done ?_
  dsimp only at pc5 sp5 g5 err5 mem5
  refine ⟨close link4 ⟨pc5, sp5, g5.trans (g4.trans (g3.trans g2))⟩, ?_⟩
  dsimp only
  rw [err5, mem5]
  exact up2 (done4.same (thenVerify_ok eq))

end BtcLean.Impl.ISA.RV64.Loop
