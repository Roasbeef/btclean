import BtcLean.Impl.ISA.RV64.LoopFail
import BtcLean.Impl.ISA.SigAddImages

/-!
  # btcd's CHECKSIGADD opcode outside tapscript on RV64

  Only a tapscript gives the engine a pointer to a record of the script path.
  Without it opcodeCheckSigAdd builds an error with the name of the opcode and
  returns it.

  Checked claims:
  * In a script without the taproot rules the function returns an error, as the
    Script rule says.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData record rvData word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- The function opens its frame and finds no record of the script path. -/
private theorem refusal_opens
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp + 1016) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (r 14 + 424) 8)
    (none : readLE (puts m sp [(0, 8, r 1), (0, 8, r 1)]) (r 14 + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigAddBase + 916 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1)]) := by
  rw [show btcdRV64OpcodeCheckSigAddBase = btcdRV64OpcodeCheckSigAddBase + BitVec.ofNat 64 0
    from rfl]
  refine region_enter (isa_region btcdRV64OpcodeCheckSigAdd 0 58).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, show sp + 1016 + -888 = sp + 128 by rw [BitVec.add_assoc]; rfl,
    ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  change readLE (storeLE 8 (storeLE 8 m (sp + 0#64) (r 1)) (sp + 0#64) (r 1)) (r 14 + 424) 8 = 0
    at none
  refine ⟨slot, ?_⟩
  rw [none, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- The function passes the message and the name of the opcode to the
concatenation. -/
private theorem refusal_asks
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (name : DataAccess p.readable (r 10 + 8) 8) (size : DataAccess p.readable (r 10 + 16) 8) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 916, r, m⟩ (fun t =>
      t.pc = btcdRV64ConcatString2TrampolineBase ∧
        t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 938 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.regs 11 = 0x5a480d ∧ t.regs 12 = 34 ∧
        t.regs 13 = readLE m (r 10 + 8) 8 ∧ t.regs 14 = readLE m (r 10 + 16) 8 ∧
        t.mem = m) := by
  refine region_enter (isa_region btcdRV64OpcodeCheckSigAdd 916 22).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  subst eq
  exact ⟨name, size, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stores of the error value and the call of the conversion. -/
private theorem refusal_fills
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp) (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 938, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 966 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        t.regs 11 = sp + 992 ∧
        ∃ a b c, t.mem = puts m sp [(992, 8, a), (1000, 8, b), (1008, 8, c)]) := by
  refine region_enter (isa_region btcdRV64OpcodeCheckSigAdd 938 28).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- After the conversion the function returns the error. -/
private theorem refusal_ends
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 966, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 1016 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m) := by
  refine region_enter (isa_region btcdRV64OpcodeCheckSigAdd 966 20).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [stack, link]
  subst eq
  exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩

variable {j : Job} {lib : Library}

/-- In a legacy or witness program script OP_CHECKSIGADD returns an error. -/
theorem checkSigAdd_runs (known : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64OpcodeCheckSigAddBase, btcdRV64OpcodeCheckSigAdd))
    (table : ∀ I m, j.extra I m → OpTable j.p I btcdRV64OpcodesBase m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (plain : j.ctx.sigVersion ≠ .tapscript) (deep : 1016 ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Runs j lib btcdRV64OpcodeCheckSigAddBase opcodeArgs 186 := by
  rintro v ⟨_, r, m⟩ op ⟨rfl, even, stack, thread, ⟨rec, ptr, len, cap, vm⟩, given⟩
  dsimp only at even stack thread rec vm given ⊢
  have deep1 : j.need ≤ v.a.depth := given.area.1
  have top := given.area.2
  have enough : j.fee ≤ j.H.room m := given.enough
  have e : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have text := known _ _ given.extra
  have T := table _ _ given.extra
  have C := code _ _ given.extra
  have tap : j.pl.tap = 0 := by
    have := given.mode
    revert this plain
    cases j.ctx.sigVersion
    · exact fun _ h => h.1
    · exact fun _ h => h.1
    · exact fun no => absurd rfl no
  have base : v.a.sp - word 1016 + 1016 = v.a.sp := BitVec.sub_add_cancel _ _
  have b0 : Body (ground j v m) (v.a.sp - word 1016) (j.need - 1016) 1016 40
      (home (ground j v m)) m 0 [(0, readLE m (v.a.sp - word 1016) 8)] m :=
    given.body (by omega) rfl fun _ h => h
  let first : Segwit.Fields := [(0, 8, r 1), (0, 8, r 1)]
  have b1 := b0.puts (st := first) (q := [(0, r 1)]) (by decide) rfl rfl
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      j.fee m (puts m (v.a.sp - word 1016) first) :=
    (b1.changed (Nat.zero_le _)).wider (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [cells, openWords]) le_rfl
  have quiet := given.holds.quiet given.frame top.ge wide (j.pl.vm + 384, 48)
    (by simp [stillWords])
  have none : readLE (puts m (v.a.sp - word 1016) first) (r 14 + 424) 8 = 0 := by
    have := read_part quiet (e.read.field 384 48 (by decide)).1 (off := 40) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    rw [vm]
    exact this.trans (e.tap.trans tap)
  have bound := given.frame.bound
  have guard := given.frame.guard
  refine .block (refusal_opens (text.now b0.stage.frame) text.1 (stack.trans base.symm)
    (by rw [thread]; exact ⟨guard.1, guard.2.1⟩) (by
      rw [thread, BitVec.toNat_add, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
      change _ < (_ + 128) % 2 ^ 64
      omega) b0.low.2.1 b0.low.2.2
      (by rw [vm]; exact Spend.rvSlot e.read e.lined.1 (by decide) (by decide) (by decide)) none)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, rec1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 rec1 mem1
  subst pc1
  rw [show puts m (v.a.sp - word 1016) first = m1 from mem1.symm] at b1
  have slot (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess j.p.readable (record btcdRV64OpcodesBase v.op + o) 8 :=
    Spend.rvSlot (T.read v.op) (record_lined T.lined) fits (by decide) even
  have field (o : Nat) (fits : o + 8 ≤ 32) :
      readLE m1 (record btcdRV64OpcodesBase v.op + word o) 8 =
        readLE m (record btcdRV64OpcodesBase v.op + word o) 8 :=
    b1.stage.frame.read ((T.fixed v.op).field o 8 fits)
  have rec2 := rec1.trans rec
  refine .block (refusal_asks (text.now b1.stage.frame) text.1
    (by rw [rec2]; exact slot 8 (by decide) (by decide))
    (by rw [rec2]; exact slot 16 (by decide) (by decide)))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, buf2, text2, len2, name2, size2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 buf2 text2 len2 name2 size2 mem2
  subst pc2 mem2
  rw [rec2] at name2 size2
  obtain ⟨name, _, short⟩ := C.names v.op
  have name3 := name2.trans (field 8 (by decide))
  have size3 := size2.trans (field 16 (by decide))
  have total : (r2 12).toNat + (r2 14).toNat ≤ 128 := by
    rw [len2, size3]
    change (readLE m (record btcdRV64OpcodesBase v.op + 16) 8).toNat ≤ 22 at short
    change 34 + (readLE m (record btcdRV64OpcodesBase v.op + 16) 8).toNat ≤ 128
    omega
  have pay := fee _ total
  refine b1.two C link2 (by decide) (sp2.trans sp1) buf2
    (by rw [text2, len2]; unfold InData; decide +kernel) (by rw [name3, size3]; exact name) rfl
    (by decide) (by decide) (by change 0 + j.H.charge _ ≤ j.H.room m; omega)
    fun ⟨_, r3, m3⟩ pc3 sp3 g3 b3 => ?_
  dsimp only at pc3 sp3 g3 b3
  subst pc3
  refine .block (refusal_fills (text.now b3.stage.frame) text.1 sp3 b3.low.2.1 b3.low.2.2)
    fun ⟨_, r4, m4⟩ ⟨pc4, link4, sp4, g4, type4, value4, x, y, z, mem4⟩ => ?_
  dsimp only at pc4 link4 sp4 g4 type4 value4 mem4
  subst pc4
  have b4 := b3.puts (st := [(992, 8, x), (1000, 8, y), (1008, 8, z)]) (q := [(0, r 1)])
    (by decide) rfl rfl
  rw [← mem4] at b4
  refine b4.box C.box link4 (by decide) sp4 type4 value4 rfl (by decide) rfl (by decide)
    (by decide) (by change 0 + j.H.charge _ + j.H.charge 24 ≤ j.H.room m; omega)
    fun ⟨_, r5, m5⟩ pc5 sp5 g5 b5 _ => ?_
  dsimp only at pc5 sp5 g5 b5
  subst pc5
  have back := b5.words.get (off := 0) rfl
  have load := b5.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  rw [show v.a.sp - word 1016 + word 0 = v.a.sp - word 1016 from BitVec.add_zero _] at back load
  refine .block (refusal_ends (text.now b5.stage.frame) text.1 sp5 back load)
    fun ⟨_, r6, m6⟩ ⟨pc6, sp6, g6, err6, mem6⟩ => .done ⟨⟨pc6.trans even,
      sp6.trans (base.trans stack.symm),
      g6.trans (g5.trans (g4.trans (g3.trans (g2.trans g1))))⟩, ?_⟩
  dsimp only at err6 mem6 ⊢
  subst mem6
  have rule : opcodeRule j.ctx 186 v.data.bytes v.next v.st = .error .badOpcode := by
    rw [← op, (given.executed (by rw [op]; decide)).2, op]
    exact ite_eq_left plain
  rw [rule]
  exact b5.failed (by change 0 + j.H.charge _ + j.H.charge 24 ≤ j.fee; omega)
    (by rw [err6]; decide)

end BtcLean.Impl.ISA.RV64.Loop
