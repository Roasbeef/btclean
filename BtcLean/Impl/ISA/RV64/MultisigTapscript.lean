import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.LoopFail

/-!
  # btcd's OP_CHECKMULTISIG in a tapscript on RV64

  BIP342 disables OP_CHECKMULTISIG. The function first looks for the record of
  the script path. If the engine has one, the function builds an error and
  returns it.

  Checked claims:
  * In a tapscript the function returns an error, as the Script rule says.
  * OP_CHECKMULTISIG meets the contract of the script loop in a tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (checkMultiSig)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- The function opens its frame and finds the record of the script path. -/
private theorem disabled_opens
    (image : Mapped btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig m)
    (run : TextAccess p btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig.size)
    (stack : r 2 = sp + 600) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (write : Span p.writable sp 648) (align : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (r 14 + 424) 8)
    (some : readLE (puts m sp [(0, 8, r 1), (0, 8, r 1)]) (r 14 + 424) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 392 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1)]) := by
  rw [show btcdRV64OpCheckMultiSigBase = btcdRV64OpCheckMultiSigBase + BitVec.ofNat 64 0
    from rfl]
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 0 58).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, show sp + 600 + -472 = sp + 128 by rw [BitVec.add_assoc]; rfl,
    ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  change readLE (storeLE 8 (storeLE 8 m (sp + 0#64) (r 1)) (sp + 0#64) (r 1)) (r 14 + 424) 8 ≠ 0
    at some
  refine ⟨slot, ?_⟩
  rw [ite_eq_left (by simpa using some)]
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl⟩

/-- The stores of the error value and the call of the conversion. -/
private theorem disabled_fills
    (image : Mapped btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig m)
    (run : TextAccess p btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig.size)
    (stack : r 2 = sp) (write : Span p.writable sp 648) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 392, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 434 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        t.regs 11 = sp + 576 ∧
        ∃ a b c, t.mem = puts m sp [(576, 8, a), (584, 8, b), (592, 8, c)]) := by
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 392 42).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- After the conversion the function returns the error. -/
private theorem disabled_ends
    (image : Mapped btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig m)
    (run : TextAccess p btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSig.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 434, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 600 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m) := by
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 434 20).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [stack, link]
  subst eq
  exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩

variable {j : Job} {lib : Library} {op : UInt8}

/-- In a tapscript the function of OP_CHECKMULTISIG returns an error. -/
theorem multisig_disabled (known : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig))
    (code : ∀ v m, j.extra v.I m → BoxCode (ground j v m) lib)
    (version : j.ctx.sigVersion = .tapscript) (deep : 600 ≤ j.need)
    (fee : j.H.charge 24 ≤ j.fee) :
    Follows j lib btcdRV64OpCheckMultiSigBase op (checkMultiSig j.ctx false) := by
  rintro v ⟨_, r, m⟩ - ⟨rfl, even, stack, thread, ⟨-, -, -, -, vm⟩, given⟩
  dsimp only at even stack thread vm given ⊢
  have deep1 : j.need ≤ v.a.depth := given.area.1
  have top := given.area.2
  have enough : j.fee ≤ j.H.room m := given.enough
  have e : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have text := known _ _ given.extra
  have tap := given.mode
  rw [version] at tap
  have base : v.a.sp - word 600 + 600 = v.a.sp := BitVec.sub_add_cancel _ _
  have b0 : Body (ground j v m) (v.a.sp - word 600) (j.need - 600) 600 40
      (home (ground j v m)) m 0 [(0, readLE m (v.a.sp - word 600) 8)] m :=
    given.body (by omega) rfl fun _ h => h
  let first : Segwit.Fields := [(0, 8, r 1), (0, 8, r 1)]
  have b1 := b0.puts (st := first) (q := [(0, r 1)]) (by decide) rfl rfl
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      j.fee m (puts m (v.a.sp - word 600) first) :=
    (b1.changed (Nat.zero_le _)).wider (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [cells, openWords]) le_rfl
  have quiet := given.holds.quiet given.frame top.ge wide (j.pl.vm + 424, 8)
    (by simp [stillWords])
  have some : readLE (puts m (v.a.sp - word 600) first) (r 14 + 424) 8 ≠ 0 := by
    have := read_first quiet (e.read.field 424 8 (by decide)).1 (k := 8) (by decide)
    rw [vm, this.trans e.tap]
    exact tap.1
  have bound := given.frame.bound
  have guard := given.frame.guard
  refine .block (disabled_opens (text.now b0.stage.frame) text.1 (stack.trans base.symm)
    (by rw [thread]; exact ⟨guard.1, guard.2.1⟩) (by
      rw [thread, BitVec.toNat_add, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
      change _ < (_ + 128) % 2 ^ 64
      omega) b0.low.2.1 b0.low.2.2
      (by rw [vm]; exact Spend.rvSlot e.read e.lined.1 (by decide) (by decide) (by decide)) some)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [show puts m (v.a.sp - word 600) first = m1 from mem1.symm] at b1
  refine .block (disabled_fills (text.now b1.stage.frame) text.1 sp1 b1.low.2.1 b1.low.2.2)
    fun ⟨_, r4, m4⟩ ⟨pc4, link4, sp4, g4, type4, value4, x, y, z, mem4⟩ => ?_
  dsimp only at pc4 link4 sp4 g4 type4 value4 mem4
  subst pc4
  have b4 := b1.puts (st := [(576, 8, x), (584, 8, y), (592, 8, z)]) (q := [(0, r 1)])
    (by decide) rfl rfl
  rw [← mem4] at b4
  refine b4.box (code _ _ given.extra) link4 (by decide) sp4 type4 value4 rfl (by decide) rfl
    (by decide) (by decide) (by change 0 + j.H.charge 24 ≤ j.H.room m; omega)
    fun ⟨_, r5, m5⟩ pc5 sp5 g5 b5 _ => ?_
  dsimp only at pc5 sp5 g5 b5
  subst pc5
  have back := b5.words.get (off := 0) rfl
  have load := b5.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  rw [show v.a.sp - word 600 + word 0 = v.a.sp - word 600 from BitVec.add_zero _] at back load
  refine .block (disabled_ends (text.now b5.stage.frame) text.1 sp5 back load)
    fun ⟨_, r6, m6⟩ ⟨pc6, sp6, g6, err6, mem6⟩ => .done ⟨⟨pc6.trans even,
      sp6.trans (base.trans stack.symm), g6.trans (g5.trans (g4.trans g1))⟩, ?_⟩
  dsimp only at err6 mem6 ⊢
  subst mem6
  have rule : checkMultiSig j.ctx false v.st = .error .tapscriptCheckMultiSig :=
    ite_eq_left version
  rw [rule]
  exact b5.failed (by change 0 + j.H.charge 24 ≤ j.fee; omega) (by rw [err6]; decide)

end BtcLean.Impl.ISA.RV64.Loop
