import BtcLean.Impl.ISA.LoopVerifyRule
import BtcLean.Impl.ISA.RV64.CheckVerifyCode
import BtcLean.Impl.ISA.RV64.LoopOpcode
import BtcLean.Impl.ISA.RV64.VerifyBool

/-!
  # btcd's OP_CHECKSIGVERIFY and OP_CHECKMULTISIGVERIFY on RV64

  The loop calls one function for each of these opcodes. The function runs the
  check on the same engine and then abstractVerify. The proof takes the
  contract of the check as a premise and gives the contract of the VERIFY form.
  The check sees the opcode byte of the VERIFY form, so its premise names the
  rule and not the opcode.

  Checked claims:
  * If the function of OP_CHECKSIG follows its rule, then OP_CHECKSIGVERIFY
    does what the Script rule says.
  * The same for OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.CheckVerify (Wraps checkMultiSig_wraps checkSig_wraps)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (ExecState Opcode ScriptError)
open BtcLean.Script.Interpreter (checkMultiSig checkSig verifyTop)

set_option maxRecDepth 32768

/-- The function at `base` follows `rule` when the loop calls it for the opcode
`op`. The rule need not be the one of that opcode. -/
def Follows (j : Job) (lib : Library) (base : Word) (op : UInt8)
    (rule : ExecState → Except ScriptError ExecState) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base opcodeArgs s →
    Served j.p lib (fun t => Back s t ∧ After j v s.mem (rule v.st) (t.regs 10) t.mem) s

variable {j : Job} {lib : Library} {op : UInt8} {base inner no : Word}
  {code : Array (BitVec 8)} {rule : ExecState → Except ScriptError ExecState} {e : ScriptError}
  {fee : Nat}

/-- A check and abstractVerify in one function follow the rule of the check and
then the rule of OP_VERIFY. -/
theorem wrapped (w : Wraps base inner code no)
    (known : ∀ I m, j.extra I m → Linked j.p I m (base, code))
    (verify : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib)
    (deep : 232 ≤ j.need)
    (price : ∀ n ≤ 29, j.fee + (j.H.charge 24 + j.H.charge n + j.H.charge 24) ≤ fee)
    (shorter : ∀ st mid, rule st = .ok mid → mid.stack.length ≤ st.stack.length)
    (run : Follows j lib inner op rule) :
    Follows ((j.pay fee).under 48) lib base op fun st => (rule st).bind (verifyTop e) := by
  rintro v ⟨_, r, m⟩ name ⟨rfl, ret, stack, thread, ⟨rec, ptr, len, cap, vm⟩, given⟩
  dsimp only at ret stack thread rec ptr len cap vm given ⊢
  obtain ⟨opens, stops, asks, closes, even, even'⟩ := w
  have some := price 0 (by decide)
  have pays : fee + j.hoard v.st.validationWeight v.room ≤ j.H.room m := given.rich
  have given1 : Given (j.under 48) v m := { given with
    rich := (Nat.add_le_add_right (by change j.fee ≤ fee; omega) _).trans given.rich }
  have deep1 : j.need + 48 ≤ v.a.depth := given.area.1
  have top : v.a.top = 48 := given.area.2
  have base1 : v.a.sp - word 48 + 48 = v.a.sp := BitVec.sub_add_cancel _ _
  have text := known _ _ given.extra
  obtain ⟨guard, bound⟩ := given.stage.guard (by omega)
  have c := given.frame.callee (k := 48) (d := v.a.depth - 48) (top := 96) (by omega) (by omega) rfl
  -- The prologue.
  refine .block (opens _ r m (v.a.sp - word 48) text.2.2 text.1 (stack.trans base1.symm)
    (by rw [thread]; exact guard) (by rw [thread, base1]; exact bound) (c.held.base c.held.write)
    c.aligned) fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, x10, x11, x12, x13, x14, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 x10 x11 x12 x13 x14 mem1
  subst pc1
  have writes : Changes [(v.a.sp - word 48, 48), slots v.a.sp] m m1 := by
    have := Segwit.puts_changes (m := m) (sp := v.a.sp - word 48) (parts := [(0, 48), (56, 40)])
      (l := [(0, 8, r 1), (0, 8, r 1), (64, 8, r 11), (56, 8, r 10), (88, 8, r 14)]) rfl
    rw [← mem1] at this
    simp only [List.map_cons, List.map_nil] at this
    rwa [show v.a.sp - word 48 + word 0 = v.a.sp - word 48 from BitVec.add_zero _,
      show v.a.sp - word 48 + word 56 = v.a.sp + word 8 by
        rw [show word 56 = word 48 + word 8 from rfl, ← BitVec.add_assoc]
        exact congrArg (· + word 8) base1] at this
  have same := area_writes given.frame.held (by omega) (by omega) writes
  have lower := given1.lower same rfl
  have now := given1.touch same
  have c1 := now.frame.callee (k := 48) (d := v.a.depth - 48) (top := 96) (by omega) (by omega) rfl
  have owned1 := fun q mem => (now.holds.owned q mem).callee now.frame (k := 48)
    (d := v.a.depth - 48) (top := 96) (by omega) (by omega)
  have saved0 : readLE m1 (v.a.sp - word 48 + word 0) 8 = r 1 := by
    rw [mem1]; exact Segwit.puts_new rfl
  have saved56 : readLE m1 (v.a.sp - word 48 + word 56) 8 = r 10 := by
    rw [mem1]; exact Segwit.puts_new rfl
  have saved88 : readLE m1 (v.a.sp - word 48 + word 88) 8 = r 14 := by
    rw [mem1]; exact Segwit.puts_new rfl
  -- The check.
  refine (run (v.lower 48) ⟨_, r1, m1⟩ name {
    pc := rfl
    even := by dsimp only; rw [link1]; exact even
    stack := sp1
    thread := g1.trans thread
    args := ⟨x10.trans rec, x11.trans ptr, x12.trans len, x13.trans cap, x14.trans vm⟩
    given := lower }).bind fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, done⟩ => ?_
  dsimp only at pc2 sp2 g2 done
  rw [link1] at pc2
  rw [sp1] at sp2
  subst pc2
  have kept0 := (frame_word c1 owned1 done.spent (o := 0) (.inl le_rfl)
    (by change 0 + 8 ≤ 96; decide)
    (by decide)).trans saved0
  have kept56 := (frame_word c1 owned1 done.spent (o := 56) (.inr (by decide))
    (by change 56 + 8 ≤ 96; decide) (by decide)).trans saved56
  have kept88 := (frame_word c1 owned1 done.spent (o := 88) (.inr (by decide))
    (by change 88 + 8 ≤ 96; decide) (by decide)).trans saved88
  have slot0 : DataAccess j.p.readable (r2 2) 8 := by
    rw [sp2, ← BitVec.add_zero (v.a.sp - word 48)]
    exact c1.load (off := 0) (by change 0 + 8 ≤ 96; decide) rfl
  have back0 : readLE m2 (r2 2) 8 = r 1 := by
    rw [sp2]
    exact (congrArg (readLE m2 · 8) (BitVec.add_zero _).symm).trans kept0
  have extra2 := j.steady _ _ _ m2 lower.extra fun x mem =>
    ⟨mem, (lower.holds.inputs (J := v.I) lower.frame lower.area.2.ge done.spent x mem).2⟩
  have text2 := known _ _ extra2
  change After j (v.lower 48) m1 (rule v.st) (r2 10) m2 at done
  change Served j.p lib _ _
  cases res : rule v.st with
  | error e1 =>
    rw [res] at done
    refine .block (stops _ r2 m2 text2.2.2 text2.1 slot0 done.bad)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, err3, mem3⟩ => .done ?_
    dsimp only at pc3 sp3 g3 err3 mem3
    subst mem3
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [pc3, back0]
      exact ret
    · dsimp only
      rw [sp3, sp2, stack]
      exact base1
    · exact g3.trans (g2.trans g1)
    · dsimp only
      rw [err3]
      exact (After.raise given1 le_rfl writes done).pay (by change j.fee ≤ fee; omega)
  | ok mid =>
    rw [res] at done
    obtain ⟨nil, J, items, eq, stage, st, same2, finish⟩ := After.second lower done
    refine .block (asks _ r2 m2 text2.2.2 text2.1 nil
      (by rw [sp2]; exact c1.load (off := 56) (by change 56 + 8 ≤ 96; decide) rfl)
      (by rw [sp2]; exact c1.load (off := 88) (by change 88 + 8 ≤ 96; decide) rfl))
      fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, op3, vm3, no3, mem3⟩ => ?_
    dsimp only at pc3 link3 sp3 g3 op3 vm3 no3 mem3
    subst pc3 mem3
    have short := shorter _ _ res
    rw [eq, List.length_map] at short
    have small := given.small
    have room1 : j.H.room m ≤ j.H.room m1 + 0 := (area_grown given.frame.held same).room
    have room2 : j.H.room m1 ≤ j.H.room m3 +
        (j.fee + j.hoard v.st.validationWeight v.room) := done.spent.grown.room
    have sp3' := sp3.trans sp2
    have extra3 : j.extra ((v.lower 48).join J).I m3 := j.steady _ _ _ _ lower.extra fun x mem =>
      ⟨.inl mem, same2 x mem⟩
    have calls : Calls (ground j ((v.lower 48).join J) m3) (v.a.depth - 48)
        btcdRV64AbstractVerifyBase ⟨btcdRV64AbstractVerifyBase, r3, m3⟩ :=
      ⟨rfl, by dsimp only; rw [link3]; exact even', g3.trans (g2.trans (g1.trans thread)), by
        dsimp only
        rw [sp3']
        exact stage⟩
    refine verifyBool (op := v.op) (cost := fee - j.fee) (verify _ _ extra3) calls
      (by omega) st st.2.1
      (op3.trans ((by rw [sp2]; exact kept56 : readLE m3 (r2 2 + 56) 8 = r 10).trans rec))
      (vm3.trans ((by rw [sp2]; exact kept88 : readLE m3 (r2 2 + 88) 8 = r 14).trans vm))
      (fun n le => by have := price n le; dsimp only [ground]; omega)
      (by dsimp only [ground]; omega)
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4⟩ spent4 value4 => ?_
    dsimp only at pc4 sp4 g4 spent4 value4
    rw [link3] at pc4
    rw [sp3'] at sp4 spent4
    subst pc4
    obtain ⟨same4, after4⟩ := finish e (fee - j.fee) fee _ _ (by omega)
      (spent4.wider (depth_cells _ _) le_rfl) value4
    have text4 := known _ _ (j.steady _ _ _ m4 extra3 fun x mem => ⟨mem, same4 x mem⟩)
    have word4 := (frame_word stage.frame (rs := [(j.pl.vm + 296, 8)]) (o := 0) (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact stage.depth) spent4 (.inl le_rfl) (by change 0 + 8 ≤ 48; decide)
        (by decide)).trans kept0
    have slot4 : DataAccess j.p.readable (r4 2) 8 := by
      rw [sp4, ← sp2]
      exact slot0
    have back4 : readLE m4 (r4 2) 8 = r 1 := by
      rw [sp4]
      exact (congrArg (readLE m4 · 8) (BitVec.add_zero _).symm).trans word4
    refine .block (closes _ r4 m4 text4.2.2 text4.1 slot4)
      fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, err5, mem5⟩ => .done ?_
    dsimp only at pc5 sp5 g5 err5 mem5
    subst mem5
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [pc5, back4]
      exact ret
    · dsimp only
      rw [sp5, sp4, stack]
      exact base1
    · exact g5.trans (g4.trans (g3.trans (g2.trans g1)))
    · dsimp only
      rw [err5]
      exact After.raise (j := j.pay fee) given le_rfl writes after4

/-- The rule of an opcode in a branch that runs. -/
theorem Follows.runs {kind : Opcode} (h : Follows j lib base op rule)
    (same : Opcode.ofByte op = kind) (plain : kind.isConditional = false)
    (eq : ∀ data next st, Script.Interpreter.execute j.ctx data next kind st = rule st) :
    Runs j lib base opcodeArgs op := by
  rintro v s rfl entered
  have := (entered.given.executed (by rw [same]; exact plain)).2
  rw [this, same, eq]
  exact h v s rfl entered

/-- What the VERIFY form of a check needs: the code of its own function and of
abstractVerify, the stack below its frame and the heap for an error. -/
structure CheckVerifies (j : Job) (lib : Library) (fee : Nat) : Prop where
  /-- OP_CHECKSIGVERIFY. -/
  checkSig : ∀ I m, j.extra I m →
    Linked j.p I m (btcdRV64OpCheckSigVerifyBase, btcdRV64OpCheckSigVerify)
  /-- OP_CHECKMULTISIGVERIFY. -/
  checkMultiSig : ∀ I m, j.extra I m →
    Linked j.p I m (btcdRV64OpCheckMultiSigVerifyBase, btcdRV64OpCheckMultiSigVerify)
  /-- abstractVerify and the calls that it makes. -/
  verify : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib
  /-- The stack for abstractVerify. -/
  deep : 232 ≤ j.need
  /-- The heap for the error of abstractVerify, beside the check. -/
  price : ∀ n ≤ 29, j.fee + (j.H.charge 24 + j.H.charge n + j.H.charge 24) ≤ fee

/-- OP_CHECKSIGVERIFY follows the Script rule if the function of OP_CHECKSIG
does. -/
theorem checkSigVerify_runs (h : CheckVerifies j lib fee)
    (run : Follows j lib btcdRV64OpcodeCheckSigBase 173 (checkSig j.ctx false)) :
    Runs ((j.pay fee).under 48) lib btcdRV64OpCheckSigVerifyBase opcodeArgs 173 :=
  (wrapped checkSig_wraps h.checkSig h.verify h.deep h.price (fun _ _ => checkSig_shorter)
    run).runs (kind := .checkSig true) (by decide) rfl fun _ _ st => checkSig_verify j.ctx st

/-- OP_CHECKMULTISIGVERIFY follows the Script rule if the function of
OP_CHECKMULTISIG does. -/
theorem checkMultiSigVerify_runs (h : CheckVerifies j lib fee)
    (run : Follows j lib btcdRV64OpCheckMultiSigBase 175 (checkMultiSig j.ctx false)) :
    Runs ((j.pay fee).under 48) lib btcdRV64OpCheckMultiSigVerifyBase opcodeArgs 175 :=
  (wrapped checkMultiSig_wraps h.checkMultiSig h.verify h.deep h.price
    (fun _ _ => checkMultiSig_shorter) run).runs (kind := .checkMultiSig true) (by decide) rfl
      fun _ _ st => checkMultiSig_verify j.ctx st

end BtcLean.Impl.ISA.RV64.Loop
