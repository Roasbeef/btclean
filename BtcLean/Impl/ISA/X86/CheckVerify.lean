import BtcLean.Impl.ISA.LoopRelink
import BtcLean.Impl.ISA.LoopVerifyRule
import BtcLean.Impl.ISA.X86.CheckVerifyCode
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.VerifyCalled

/-!
  # btcd's OP_CHECKSIGVERIFY and OP_CHECKMULTISIGVERIFY on x86-64

  The loop calls one function for each of these opcodes. The function runs the
  check on the same engine and then abstractVerify. As on RV64, the proof takes
  the contract of the check as a premise and gives the contract of the VERIFY
  form. The check sees the opcode byte of the VERIFY form, so its premise names
  the rule and not the opcode.

  Checked claims:
  * If the function of OP_CHECKSIG follows its rule, then OP_CHECKSIGVERIFY
    does what the Script rule says.
  * The same for OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Impl.ISA.X86.CheckVerify (Wraps checkMultiSig_wraps checkSig_wraps)
open BtcLean.Script (ExecState Opcode ScriptError)
open BtcLean.Script.Interpreter (checkMultiSig checkSig verifyTop)

set_option maxRecDepth 32768

/-- The function at `base` follows `rule` when the loop calls it for the opcode
`op`. The rule need not be the one of that opcode. -/
def Follows (j : Job) (lib : Library) (base : Word) (op : UInt8)
    (rule : ExecState → Except ScriptError ExecState) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base opcodeArgs s →
    Served j.p lib (fun t => Back s t ∧ After j v s.mem (rule v.st) (t.regs 0) t.mem) s

variable {j : Job} {lib : Library} {op : UInt8} {base inner no : Word} {d : Nat}
  {code : Array (BitVec 8)} {rule : ExecState → Except ScriptError ExecState} {e : ScriptError}
  {fee : Nat}

/-- A check and abstractVerify in one function follow the rule of the check and
then the rule of OP_VERIFY. -/
theorem wrapped (w : Wraps base inner code no)
    (known : ∀ I m, j.extra I m → Linked j.p I m (base, code))
    (verify : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m)
    (named : ∀ (v : Visit) m, j.extra v.I m → Named j.p v.I m (record btcdAMD64OpcodesBase op))
    (deep : 256 + d ≤ j.need ∧ 320 ≤ j.need)
    (price : ∀ (v : Visit) m, j.extra v.I m → j.fee + (j.H.charge ((readLE m
      (record btcdAMD64OpcodesBase op + 16) 8).toNat + 7) + j.H.charge 24) ≤ fee)
    (run : Follows j lib inner op rule) :
    Follows ((j.pay fee).under 56) lib base op fun st => (rule st).bind (verifyTop e) := by
  rintro v ⟨here, r, f, m, fs⟩ rfl
    ⟨⟨rfl, stack, thread, low, high⟩, link, user, ⟨rec, ptr, len, cap, vm⟩, given⟩
  dsimp only at stack thread low high link rec ptr len cap vm given ⊢
  rw [← stack] at link
  obtain ⟨opens, stops, asks, closes, can, can'⟩ := w
  have some := price _ _ given.extra
  have pays : fee + j.hoard v.st.validationWeight v.room ≤ j.H.room m := given.rich
  have given1 : Given (j.under 56) v m := { given with
    rich := (Nat.add_le_add_right (by change j.fee ≤ fee; omega) _).trans given.rich }
  have deep1 : j.need + 56 ≤ v.a.depth := given.area.1
  have top : v.a.top = 48 := given.area.2
  have base1 : v.a.sp - word 56 + 56 = v.a.sp := BitVec.sub_add_cancel _ _
  have text := known _ _ given.extra
  have bound := given.frame.bound
  have c := given.frame.callee (k := 56) (d := v.a.depth - 56) (top := 104) (by omega)
    (by omega) rfl
  -- The prologue.
  refine .block (opens _ r f m fs (v.a.sp - word 56) text.2.2 text.1 (stack.trans base1.symm)
    (by rw [thread]; exact user.read given.frame.guard.2.1) (by rw [thread, base1]; omega)
    (user.write (c.held.base c.held.write)))
    fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 regs1 mem1
  subst pc1
  let first : Segwit.Fields := [(48, 8, r 5), (72, 8, r 3), (64, 8, r 0), (96, 8, r 6)]
  have puts1 (w : Word) : storeLE 8 (Segwit.puts m (v.a.sp - word 56) first) (v.a.sp - word 56) w =
      Segwit.puts m (v.a.sp - word 56) (first ++ [(0, 8, w)]) := by
    change _ = storeLE 8 (Segwit.puts m (v.a.sp - word 56) first) (v.a.sp - word 56 + word 0) w
    rw [show v.a.sp - word 56 + word 0 = v.a.sp - word 56 from BitVec.add_zero _]
  rw [show storeLE 8 (Segwit.puts m (v.a.sp - word 56) _) (v.a.sp - word 56) _ = _ from
    puts1 _] at mem1
  have writes : Changes [(v.a.sp - word 56, 56), slots v.a.sp] m m1 := by
    have := Segwit.puts_changes (m := m) (sp := v.a.sp - word 56) (parts := [(0, 56), (64, 40)])
      (l := first ++ [(0, 8, here + 37)]) rfl
    rw [← mem1] at this
    simp only [List.map_cons, List.map_nil] at this
    rwa [show v.a.sp - word 56 + word 0 = v.a.sp - word 56 from BitVec.add_zero _,
      show v.a.sp - word 56 + word 64 = v.a.sp + word 8 by
        rw [show word 64 = word 56 + word 8 from rfl, ← BitVec.add_assoc]
        exact congrArg (· + word 8) base1] at this
  have same := area_writes given.frame.held (by omega) (by omega) writes
  have lower := given1.lower same rfl
  have now := given1.touch same
  have c1 := now.frame.callee (k := 56) (d := v.a.depth - 56) (top := 104) (by omega)
    (by omega) rfl
  have owned1 := fun q mem => (now.holds.owned q mem).callee now.frame (k := 56)
    (d := v.a.depth - 56) (top := 104) (by omega) (by omega)
  have saved0 : readLE m1 (v.a.sp - word 56) 8 = here + 37 := by
    rw [mem1, ← puts1]; exact Scan.read_eight _ _ _
  have saved56 : readLE m1 (v.a.sp - word 56 + word 56) 8 = readLE m (r 4) 8 := by
    rw [mem1, Segwit.puts_old rfl, stack]
    exact congrArg (readLE m · 8) base1
  have saved64 : readLE m1 (v.a.sp - word 56 + word 64) 8 = r 0 := by
    rw [mem1]; exact Segwit.puts_new rfl
  have saved96 : readLE m1 (v.a.sp - word 56 + word 96) 8 = r 6 := by
    rw [mem1]; exact Segwit.puts_new rfl
  have still {k : Nat} (far : k ≠ 4 ∧ k ≠ 5) : r1 k = r k := regs1 k far.1 far.2
  -- The check.
  refine (run (v.lower 56) ⟨_, r1, f1, m1, fs1⟩ rfl {
    run := ⟨rfl, sp1, (still (by decide)).trans thread, (still (by decide)).trans low,
      (still (by decide)).trans high⟩
    canonical := (congrArg BitVec.toNat saved0).trans_lt can
    user := user
    args := ⟨(still (by decide)).trans rec, (still (by decide)).trans ptr,
      (still (by decide)).trans len, (still (by decide)).trans cap, (still (by decide)).trans vm⟩
    given := lower }).bind fun ⟨_, r2, f2, m2, fs2⟩ ⟨⟨pc2, sp2, g2, low2, high2⟩, done⟩ => ?_
  dsimp only at pc2 sp2 g2 low2 high2 done
  rw [sp1, saved0] at pc2
  rw [sp1] at sp2
  subst pc2
  have kept56 := (frame_word c1 owned1 done.spent (o := 56) (.inr (by decide))
    (by change 56 + 8 ≤ 104; decide) (by decide)).trans saved56
  have kept64 := (frame_word c1 owned1 done.spent (o := 64) (.inr (by decide))
    (by change 64 + 8 ≤ 104; decide) (by decide)).trans saved64
  have kept96 := (frame_word c1 owned1 done.spent (o := 96) (.inr (by decide))
    (by change 96 + 8 ≤ 104; decide) (by decide)).trans saved96
  have read : UserSpan j.p.readable (v.a.sp - word 56) 104 :=
    user.read (c1.held.base c1.held.read)
  have extra2 := j.steady _ _ _ m2 lower.extra fun x mem =>
    ⟨mem, (lower.holds.inputs (J := v.I) lower.frame lower.area.2.ge done.spent x mem).2⟩
  have text2 := known _ _ extra2
  have thread2 := g2.trans ((still (by decide)).trans thread)
  have leave {q : Nat → Word} {heap : Memory} {t : State}
      (h : CheckVerify.Leaves q heap (v.a.sp - word 56) t)
      (word56 : readLE heap (v.a.sp - word 56 + 56) 8 = readLE m (r 4) 8)
      (g : q 14 = v.g) (l : q 46 = 0) (u : q 47 = 0) :
      Back ⟨here, r, f, m, fs⟩ t :=
    ⟨h.1.trans word56, h.2.1.trans (by
      change _ = r 4 + 8
      rw [stack, ← base1, BitVec.add_assoc, base1]
      rfl), (h.2.2.1 14 (by decide) (by decide)).trans (g.trans thread.symm),
      (h.2.2.1 46 (by decide) (by decide)).trans l, (h.2.2.1 47 (by decide) (by decide)).trans u⟩
  change After j (v.lower 56) m1 (rule v.st) (r2 0) m2 at done
  change Served j.p lib _ _
  cases res : rule v.st with
  | error e1 =>
    rw [res] at done
    refine .block (stops _ r2 f2 m2 fs2 (v.a.sp - word 56) text2.2.2 text2.1 sp2 read
      ((congrArg BitVec.toNat kept56).trans_lt link) done.bad) fun t gone => .done
        ⟨leave gone kept56 thread2 low2 high2, ?_⟩
    rw [gone.2.2.2, gone.2.2.1 0 (by decide) (by decide)]
    exact (After.raise given1 (by decide) writes done).pay (by change j.fee ≤ fee; omega)
  | ok mid =>
    rw [res] at done
    refine .block (asks _ r2 f2 m2 fs2 (v.a.sp - word 56) text2.2.2 text2.1 sp2 read
      (user.write (c1.held.base c1.held.write)) (by obtain ⟨_, _, nil, _⟩ := done; exact nil))
      fun ⟨_, r3, f3, m3, fs3⟩ ⟨pc3, sp3, op3, vm3, no3, regs3, mem3⟩ => ?_
    dsimp only at pc3 sp3 op3 vm3 no3 regs3 mem3
    subst pc3
    -- The first call with the return address of the second one.
    have writes3 : Changes [(v.a.sp - word 56, 56), slots v.a.sp] m
        (storeLE 8 m1 (v.a.sp - word 56) (here + 62)) :=
      writes.trans (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
    have same3 := area_writes given.frame.held (by omega) (by omega) writes3
    have lower3 := given1.lower same3 rfl
    have done3 : After j (v.lower 56) (storeLE 8 m1 (v.a.sp - word 56) (here + 62)) (.ok mid)
        (r2 0) m3 := by
      rw [mem3]
      exact done.relink lower (here + 62)
    obtain ⟨-, J, items, eq, stage, st, same2, finish⟩ := After.second lower3 done3
    have extra3 : j.extra ((v.lower 56).join J).I m3 :=
      j.steady _ _ _ _ lower3.extra fun x mem => ⟨.inl mem, same2 x mem⟩
    have rec3 : r3 0 = record btcdAMD64OpcodesBase v.op := op3.trans (kept64.trans rec)
    have vm3' : r3 3 = j.pl.vm := vm3.trans (kept96.trans vm)
    have link3 : readLE m3 (v.a.sp - word 56) 8 = here + 62 := by
      rw [mem3]; exact Scan.read_eight _ _ _
    have room1 : j.H.room m ≤ j.H.room (storeLE 8 m1 (v.a.sp - word 56) (here + 62)) + 0 :=
      (area_grown given.frame.held same3).room
    have room2 : j.H.room (storeLE 8 m1 (v.a.sp - word 56) (here + 62)) ≤ j.H.room m3 +
        (j.fee + j.hoard v.st.validationWeight v.room) := done3.spent.grown.room
    have price3 := price _ _ extra3
    -- abstractVerify.
    have run3 : X86.Runs btcdAMD64AbstractVerifyBase (v.a.sp - word 56) v.g
        ⟨btcdAMD64AbstractVerifyBase, r3, f3, m3, fs3⟩ :=
      ⟨rfl, sp3, (regs3 14 (by decide) (by decide) (by decide) (by decide)).trans thread2,
        (regs3 46 (by decide) (by decide) (by decide) (by decide)).trans low2,
        (regs3 47 (by decide) (by decide) (by decide) (by decide)).trans high2⟩
    have name3 : Named j.p ((v.lower 56).join J).I m3 (r3 0) := by
      rw [rec3]
      exact named _ _ extra3
    have called := verify_called (G := ground j ((v.lower 56).join J) m3) (a := (v.lower 56).a)
      (cost := fee - j.fee) (s := ⟨btcdAMD64AbstractVerifyBase, r3, f3, m3, fs3⟩)
      (verify _ _ extra3) name3 rfl stage given.holds.engine.write st run3
      ((congrArg BitVec.toNat link3).trans_lt can') vm3'
      (by change 256 + d ≤ v.a.depth - 56 ∧ 320 ≤ v.a.depth - 56; omega) rfl
      (by dsimp only [ground]; rw [rec3]; omega) (by dsimp only [ground]; omega)
    refine called.bind
      fun ⟨_, r4, f4, m4, fs4⟩ ⟨⟨pc4, sp4, g4, low4, high4⟩, value4, spent4⟩ => ?_
    dsimp only at pc4 sp4 g4 low4 high4 value4 spent4
    rw [sp3, link3] at pc4
    rw [sp3] at sp4
    subst pc4
    obtain ⟨same4, after4⟩ := finish e (fee - j.fee) fee _ _ (by omega) spent4 value4
    have text4 := known _ _ (j.steady _ _ _ m4 extra3 fun x mem => ⟨mem, same4 x mem⟩)
    have total : After ((j.pay fee).under 56) v m (verifyTop e mid) (r4 0) m4 :=
      After.raise (j := j.pay fee) given (by decide) writes3 after4
    have word56 : readLE m4 (v.a.sp - word 56 + 56) 8 = readLE m (r 4) 8 := by
      rw [base1, total.link given, stack]
    change Served j.p lib _ _
    refine .block (closes _ r4 f4 m4 fs4 (v.a.sp - word 56) text4.2.2 text4.1 sp4 read
      ((congrArg BitVec.toNat word56).trans_lt link)) fun t gone => .done
        ⟨leave gone word56 (g4.trans ((regs3 14 (by decide) (by decide) (by decide)
          (by decide)).trans thread2)) low4 high4, ?_⟩
    rw [gone.2.2.2, gone.2.2.1 0 (by decide) (by decide)]
    exact total

/-- The rule of an opcode in a branch that runs. -/
theorem Follows.runs {kind : Opcode} (h : Follows j lib base op rule)
    (same : Opcode.ofByte op = kind) (plain : kind.isConditional = false)
    (eq : ∀ data next st, Script.Interpreter.execute j.ctx data next kind st = rule st) :
    Handles j lib base opcodeArgs op := by
  rintro v s rfl entered
  have := (entered.given.executed (by rw [same]; exact plain)).2
  rw [this, same, eq]
  exact h v s rfl entered

/-- What the VERIFY form of a check needs: the code of its own function and of
abstractVerify, the stack below its frame and the heap for an error. A runtime
call may use `d` bytes of stack. -/
structure CheckVerifies (j : Job) (lib : Library) (d fee : Nat) : Prop where
  /-- OP_CHECKSIGVERIFY. -/
  checkSig : ∀ I m, j.extra I m →
    Linked j.p I m (btcdAMD64OpCheckSigVerifyBase, btcdAMD64OpCheckSigVerify)
  /-- OP_CHECKMULTISIGVERIFY. -/
  checkMultiSig : ∀ I m, j.extra I m →
    Linked j.p I m (btcdAMD64OpCheckMultiSigVerifyBase, btcdAMD64OpCheckMultiSigVerify)
  /-- abstractVerify and the calls that it makes. -/
  verify : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m
  /-- The names of the two opcodes. -/
  named : ∀ op ∈ [(173 : UInt8), 175], ∀ (v : Visit) m, j.extra v.I m →
    Named j.p v.I m (record btcdAMD64OpcodesBase op)
  /-- The stack for abstractVerify. -/
  deep : 256 + d ≤ j.need ∧ 320 ≤ j.need
  /-- The heap for the error of abstractVerify, beside the check. -/
  price : ∀ op ∈ [(173 : UInt8), 175], ∀ (v : Visit) m, j.extra v.I m →
    j.fee + (j.H.charge ((readLE m (record btcdAMD64OpcodesBase op + 16) 8).toNat + 7) +
      j.H.charge 24) ≤ fee

/-- OP_CHECKSIGVERIFY follows the Script rule if the function of OP_CHECKSIG
does. -/
theorem checkSigVerify_runs (h : CheckVerifies j lib d fee)
    (run : Follows j lib btcdAMD64OpcodeCheckSigBase 173 (checkSig j.ctx false)) :
    Handles ((j.pay fee).under 56) lib btcdAMD64OpCheckSigVerifyBase opcodeArgs 173 :=
  (wrapped checkSig_wraps h.checkSig h.verify (h.named _ (by decide)) h.deep
    (h.price _ (by decide)) run).runs (kind := .checkSig true)
    (by decide) rfl fun _ _ st => checkSig_verify j.ctx st

/-- OP_CHECKMULTISIGVERIFY follows the Script rule if the function of
OP_CHECKMULTISIG does. -/
theorem checkMultiSigVerify_runs (h : CheckVerifies j lib d fee)
    (run : Follows j lib btcdAMD64OpCheckMultiSigBase 175 (checkMultiSig j.ctx false)) :
    Handles ((j.pay fee).under 56) lib btcdAMD64OpCheckMultiSigVerifyBase opcodeArgs 175 :=
  (wrapped checkMultiSig_wraps h.checkMultiSig h.verify (h.named _ (by decide)) h.deep
    (h.price _ (by decide)) run).runs
    (kind := .checkMultiSig true) (by decide) rfl fun _ _ st => checkMultiSig_verify j.ctx st

end BtcLean.Impl.ISA.X86.Loop
