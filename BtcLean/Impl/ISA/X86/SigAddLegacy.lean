import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopFail

/-!
  # btcd's OP_CHECKSIGADD outside of tapscript, on x86-64

  Only tapscript has OP_CHECKSIGADD. For every other script the function looks
  at the taproot context of the engine, finds nil and returns a script error.
  The message has the name of the opcode.

  Checked claims:
  * Without a taproot context the function returns an error, as the Script rule
    says for an unknown opcode.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData amdData record word)

set_option maxRecDepth 65536

namespace SigAdd

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpcodeCheckSigAddBase

/-- The frame of the function and its argument slots. -/
abbrev layout : Layout := ⟨1016, 40⟩

variable {p : Permissions} {H : GoHeap} {sp g link vm op : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- Without a taproot context the function joins the message. -/
theorem asks (h : Kept p H layout sp g depth I start first [(1016, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSigAdd)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 1016) g s) (r0 : s.regs 0 = op)
    (r6 : s.regs 6 = vm) (read : UserSpan p.readable (vm + 424) 8)
    (none : ∀ m, Kept p H layout sp g depth I start first [(1016, 8, link)] 0 m →
      readLE m (vm + 424) 8 = 0)
    (one : UserSpan p.readable (op + 8) 8) (two : UserSpan p.readable (op + 16) 8) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first [(1016, 8, link)] 0
        m ∧
      Enters btcdAMD64ConcatString2Base (here + word 1167) sp g m u ∧ u.regs 0 = 0 ∧
      u.regs 3 = 0xacc0a6 ∧ u.regs 1 = 34 ∧ u.regs 7 = readLE m (op + 8) 8 ∧
      u.regs 6 = readLE m (op + 16) 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 1016 1008 888 [(1016, 8, link)]
  rename_i m0 k0
  have nil := none m0 k
  simp only [r6]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by simpa using nil)]
  go_step text run [r0]
  exact ⟨one, two, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The function stores the error and asks for its conversion. -/
theorem fills : Fills here btcdAMD64OpcodeCheckSigAdd layout 1167 1215 984 := by
  intro p H sp g link depth cost I start first s code user deep k run
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 984 8 (26) rfl
  go_step text run []
  go_put user code k text 992 8 (s.regs 0) rfl
  go_step text run []
  go_put user code k text 1000 8 (s.regs 3) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The function returns the error. -/
theorem ends {cost : Nat}
    (k : Kept p H layout sp g depth I start first [(1016, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSigAdd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 1215) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 1024) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 1016 8 link
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨k.get user 1008 8 (by decide), k.get user 1016 8 (by decide),
    by rwa [show readLE s.mem (sp + 1016#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end SigAdd

variable {j : Job} {lib : Library} {d : Nat}

/-- opcodeCheckSigAdd fails outside of tapscript, as the Script rule says. -/
theorem sigAdd_refuses (old : j.ctx.sigVersion ≠ .tapscript)
    (known : ∀ I m, j.extra I m → Linked j.p I m (SigAdd.here, btcdAMD64OpcodeCheckSigAdd))
    (table : ∀ I m, j.extra I m → OpTable j.p I btcdAMD64OpcodesBase m)
    (error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 1024 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Handles j lib SigAdd.here opcodeArgs 186 := by
  intro v s op e
  have g := e.given
  have user := e.user
  have code := known _ _ g.extra
  have table := table _ _ g.extra
  have error := error _ _ g.extra
  have room : j.fee ≤ j.H.room s.mem := g.enough
  have area : j.need ≤ v.a.depth ∧ v.a.top = 48 := g.area
  have engine := g.holds.engine
  have base : v.a.sp - word 1016 + word 1016 = v.a.sp := BitVec.sub_add_cancel _ _
  have k0 := Kept.under (L := SigAdd.layout) (d := j.need - 1016) g.frame
    (show 1016 + (j.need - 1016) ≤ v.a.depth by omega) (show 8 + 40 ≤ v.a.top by omega) (by decide)
  have read (o : Word) (fits : o.toNat + 8 ≤ 32) :
      Span j.p.readable (record btcdAMD64OpcodesBase v.op + o) 8 := by
    simpa using (table.read v.op).field o.toNat 8 fits
  have same (o : Word) (fits : o.toNat + 8 ≤ 32) {m : Memory} {c : Nat} {l : Segwit.Fields}
      (k : Kept j.p j.H SigAdd.layout (v.a.sp - word 1016) v.g (j.need - 1016) v.I s.mem s.mem l c
        m) : readLE m (record btcdAMD64OpcodesBase v.op + o) 8 =
        readLE s.mem (record btcdAMD64OpcodesBase v.op + o) 8 := by
    refine k.frame.read ?_
    simpa using (table.fixed v.op).field o.toNat 8 fits
  have tap : j.pl.tap = 0 := by
    have := g.mode
    revert this old
    cases j.ctx.sigVersion
    · exact fun _ h => h.1
    · exact fun _ h => h.1
    · exact fun no => absurd rfl no
  refine Served.block (SigAdd.asks (vm := j.pl.vm) k0 code user (by omega)
    (by rw [base]; exact e.run) e.args.1 e.args.2.2.2.2 (user.read (engine.read.field 424 8
      (by decide))) (fun m k => ?_) (user.read (read 8 (by decide))) (user.read (read 16
      (by decide)))) fun u ⟨m, k, at1, r0, r3, r1, r7, r6⟩ => ?_
  · have wide := (k.over g.frame (show 1016 ≤ v.a.depth by omega)).wider
      (qs := slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact .head _) le_rfl
    have quiet := g.holds.quiet g.frame area.2.ge wide (j.pl.vm + 384, 48) (by simp [stillWords])
    have := read_part quiet (engine.read.field 384 48 (by decide)).1 (off := 40) (k := 8)
      (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans (engine.tap.trans tap)
  rw [same 8 (by decide) k] at r7
  rw [same 16 (by decide) k] at r6
  obtain ⟨name, _, size⟩ := error.names v.op
  have text : InData amdData 0xacc0a6 34 := by unfold InData; decide +kernel
  have total : 34 + (readLE s.mem (record btcdAMD64OpcodesBase v.op + 16) 8).toNat ≤ 128 := by
    omega
  have pay := fee _ total
  refine PayToHash.concat_call error.joins k at1 error.join (by omega) (by decide) r0 r3
    (congrArg _ r1) r7 (congrArg _ r6) (text.span error.data) (name.span error.data) (by
      change 0 + j.H.charge (34 + _) ≤ _
      omega) (of_decide_eq_true rfl) (by decide) fun t run k => ?_
  refine fail_fill error code user SigAdd.fills (by decide) (by omega) (by decide) k run (by
      change 0 + j.H.charge (34 + _) + _ ≤ _
      omega) fun u run k => ?_
  refine Served.block (SigAdd.ends k code user e.canonical run) fun w ⟨run, err, mem⟩ => .done
    ⟨?_, ?_⟩
  · have up : v.a.sp - word 1016 + word 1024 = v.a.sp + 8 := by
      rw [show word 1024 = word 1016 + 8 by decide, ← BitVec.add_assoc, base]
    rw [up] at run
    unfold Back
    rwa [e.run.stack, e.run.thread]
  · have bad : opcodeRule j.ctx 186 v.data.bytes v.next v.st = .error .badOpcode := by
      rw [← op, (g.executed (by rw [op]; decide)).2, op]
      exact ite_eq_left old
    rw [bad]
    refine ⟨?_, by dsimp only; rw [err]; decide⟩
    rw [mem]
    refine (k.over g.frame (show 1016 ≤ v.a.depth by omega)).wider (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _) ?_
    change 0 + j.H.charge (34 + _) + _ ≤ _
    omega

end BtcLean.Impl.ISA.X86.Loop
