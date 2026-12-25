import BtcLean.Impl.ISA.RV64.ExecuteEqualLeave
import BtcLean.Impl.ISA.RV64.ExecuteOpcodeError
import BtcLean.Impl.ISA.RV64.ScriptHashSteps
import BtcLean.Impl.ISA.RV64.ScriptHashVerifyFail
import BtcLean.Impl.ISA.RV64.ScriptHashVerifyPop

/-!
  # OP_EQUALVERIFY in the opcode loop on RV64

  Checked claims:
  * From Step with two equal items, every run of OP_EQUALVERIFY comes back to
    the loop with both items gone, and the premises of the loop hold again.
  * With two different items, Execute returns a script error.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap index left right lcap rcap : Word}
  {bytes : List UInt8} {step : State} {depth pos d e ordinal count : Nat}

/-- OP_EQUALVERIFY removes two equal items or ends the run. -/
theorem equalVerifyStep (makes : GoType.Makes p lib H e) (concats : Concats p lib H)
    (boxes : Boxes p lib H)
    (w : World p H I m old g vm pair main depth) (deep : 480 ≤ depth ∧ 344 + e ≤ depth)
    (code : Handlers p I m) (verify : VerifyCode p I m)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat (d + 2)
        ordinal count step)
    (valid : ScriptIndex index) (bound : d + 2 ≤ 1000) (limit : count < 201)
    (small : bytes.length ≤ 10000) (inside : pos < bytes.length) (byte : bytes[pos] = 136)
    (second : SliceAt step.mem (StackPush.slot main (d + 1)) right 20 rcap)
    (first : SliceAt step.mem (StackPush.slot main d) left 20 lcap)
    (lefts : Span I left 20 ∧ Span p.readable left 20)
    (rights : Span I right 20 ∧ Span p.readable right 20) (distinct : right ≠ left)
    (room : H.charge 1 + H.charge 21 + H.charge 24 ≤ H.room m) (even : ra &&& ~~~1 = ra)
    (failed : ∀ u, ¬(∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) →
      u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g → u.regs 10 = btcdRV64ErrorITabBase →
      (∀ x, I x → u.mem x = m x) → Served p lib post u)
    (next : ∀ u, (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) →
      Advanced p H I m step.mem old g vm pair main ra data index bytes depth
        (pos + 1) cap.toNat d ordinal (count + 1) (H.charge 1) d u →
      Served p lib post u) :
    Served p lib post step := by
  have env := w.wide script
  have script1 : ParseInput p (Wide H I old) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  refine Served.block (PushReady.equalVerify (r := fun _ => g) ready valid env.held env.setup
    env.images env.parser script1 env.code env.dispatch env.table env.clear env.free env.frame
    env.array bound limit small inside byte) ?_
  rintro h ⟨-, call, at_⟩
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  have code1 := code.after frame1 fun _ => id
  have verify1 := verify.after frame1 fun _ => id
  have low := w1.frame.held.deep
  dsimp only at low
  have f := w1.frame.callee (k := 296) (d := depth - 296) (top := 688) (by dsimp only; omega)
    (show 688 ≤ 296 + 392 by decide) (by decide)
  have own := w1.engine.callee w1.frame (k := 296) (d := depth - 296) (top := 688)
    (by dsimp only; omega) (show 688 ≤ 296 + 392 by decide)
  have items := w1.items.callee w1.frame (k := 296) (d := depth - 296) (top := 688)
    (by dsimp only; omega) (show 688 ≤ 296 + 392 by decide)
  have sp := handler_base (old := old) (depth := depth) 296 120 (depth - 296) 688 rfl
  have second1 : SliceAt h.mem (StackPush.slot main (d + 1)) right 20 rcap :=
    ⟨(at_.previous (d + 1) (by omega) 0 (by decide)).trans second.1,
      (at_.previous (d + 1) (by omega) 8 (by decide)).trans second.2.1,
      (at_.previous (d + 1) (by omega) 16 (by decide)).trans second.2.2⟩
  have first1 : SliceAt h.mem (StackPush.slot main d) left 20 lcap :=
    ⟨(at_.previous d (by omega) 0 (by decide)).trans first.1,
      (at_.previous d (by omega) 8 (by decide)).trans first.2.1,
      (at_.previous d (by omega) 16 (by decide)).trans first.2.2⟩
  have answer : decide (∀ j : Nat, j < 20 → h.mem (right + word j) = h.mem (left + word j)) =
      decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) :=
    decide_eq_decide.mpr (forall_congr' fun j => forall_congr' fun hj => by
      rw [frame1.same _ (rights.1.2 j hj), frame1.same _ (lefts.1.2 j hj)])
  obtain ⟨pc, r, m1⟩ := h
  obtain rfl : pc = _ := call.1
  obtain ⟨-, link, top, thread, opcode, -, -, -, receiver⟩ := call
  have place : (StackArea.callee ⟨base old, depth, 392⟩ 296 (depth - 296) 688).sp.toNat ≤
      (dispatchBase old).toNat := handler_base_le (j := 120) rfl (by omega)
  have down : (StackArea.callee ⟨base old, depth, 392⟩ 296 (depth - 296) 688).sp - word 184 =
      dispatchBase old - word 304 := by
    rw [← sp, show word 304 = word 120 + word 184 from rfl]
    grind
  have space := grown1.room
  dsimp only at space
  refine verifyPop makes f own aligned.1 items aligned.2 apart
    ⟨show 184 ≤ depth - 296 by omega, show 48 + e ≤ depth - 296 by omega⟩
    (show 168 ≤ 688 by decide) verify1 code1 link (top.trans sp.symm) thread opcode receiver bound
    at_.header second1 first1 lefts rights distinct (by omega) fun r2 heap bit same sp2 g2 a2 b2
      check => ?_
  dsimp only at answer
  rw [answer] at same
  -- What a return of the opcode gives to the dispatcher.
  have link_ {cost : Nat} {out : Memory}
      (l : Left p H (StackArea.callee ⟨base old, depth, 392⟩ 296 (depth - 296) 688) g I vm main d
        cost m1 out) : readLE out (dispatchBase old) 8 = readLE m1 (dispatchBase old) 8 := by
    have := l.link
    rwa [show _ + word 120 = dispatchBase old from sp] at this
  have rest_ {cost : Nat} {out : Memory}
      (l : Left p H (StackArea.callee ⟨base old, depth, 392⟩ 296 (depth - 296) 688) g I vm main d
        cost m1 out) (x : Word) (safe : H.Safe (dispatchBase old) m1 x)
      (far : 304 + 48 ≤ (x - (dispatchBase old - word 304)).toNat)
      (miss : 8 ≤ (x - (vm + 296)).toNat) (gap : 24 ≤ (x - StackPush.slot main d).toNat) :
      out x = m1 x := l.rest x (safe.deeper place) (by rw [down]; exact far) miss gap
  cases bit with
  | true =>
    refine verifyPass f (show 168 ≤ 688 by decide) verify1 check (by decide) sp2 g2 a2 b2
      fun t tpc top tg nil mem => ?_
    refine Served.block (handlerAdvance (reach := 304) (t := t) (h := ⟨_, r, m1⟩)
      (cost := H.charge 1) w (by omega) script at_ (e := d) (by omega) apart
      (fun {r heap} eq mapped rsp saved access => ?_) (top.trans sp) tg nil
      (mem ▸ check.left.frame.same) (mem ▸ check.left.grown) (mem ▸ link_ check.left)
      (mem ▸ rest_ check.left) (mem ▸ check.header)) ?_
    · rw [tpc]
      exact leaveEqualDispatch mapped env.dispatch.2.1 rsp saved (by decide) access
    rintro u ⟨-, adv⟩
    exact next u (of_decide_eq_true same.symm) adv
  | false =>
    refine verifyFail concats boxes f own items (show 184 ≤ depth - 296 by omega)
      (show 168 ≤ 688 by decide) (by omega) verify1 check (by decide) sp2 g2 a2 b2
      (by dsimp only; omega) fun t tpc top tg tag left_ => ?_
    have callers := (callersKeptBelow w1 (reach := 304) (e := d) (by omega) (by omega) apart
      left_.frame.same (link_ left_) fun x safe a b c =>
        rest_ left_ x safe a b (c d le_rfl (by omega))).1
    have kept1 : Preserved (Around I old) old 296 m m1 := fun b n span away =>
      at_.kept b n (span.mono fun _ => .inl) away
    have back : HandlerFrame p (Around I old) m old vm main ra g data index bytes pos
        cap.toNat (d + 2) ordinal
        count step ⟨_, r, m1⟩ := { at_ with kept := kept1 }
    obtain ⟨u, leave, pc, usp, ug, utag, -, mem⟩ := back.failed (t := t)
      (fun {r heap} eq mapped rsp saved access => by
        rw [tpc]
        exact leaveEqualDispatch mapped env.dispatch.2.1 rsp saved (by decide) access)
      (top.trans sp) tg tag callers.around w.env.images w.env.code w.env.dispatch w.env.frame
      (front (w.frame.held.base w.frame.held.read) (by dsimp only; omega)) w.frame.aligned even
    refine .code leave (failed u (of_decide_eq_false same.symm) pc usp ug utag fun x input => ?_)
    rw [mem]
    exact (left_.frame.same x input).trans (frame1.same x input)

end BtcLean.Impl.ISA.RV64.ScriptHash
