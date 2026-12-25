import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopFail
import BtcLean.Impl.ISA.X86.MultisigPaused

/-!
  # btcd's OP_CHECKMULTISIG in a tapscript, on x86-64

  Tapscript has no OP_CHECKMULTISIG. The function looks at the taproot context of
  the engine first, and it returns a script error if there is one.

  Checked claims:
  * In a tapscript the function returns an error for every state, as the Script
    rule says. The loop calls the same function for OP_CHECKMULTISIGVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Multisig (here layout)
open BtcLean.Script.Interpreter (checkMultiSig)

set_option maxRecDepth 65536

namespace MultisigTap

variable {p : Permissions} {H : GoHeap} {sp g link vm : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- With a taproot context the function goes to its error. -/
theorem stops (h : Kept p H layout sp g depth I start first [(592, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs here (sp + word 592) g s) (r6 : s.regs 6 = vm)
    (read : UserSpan p.readable (vm + 424) 8)
    (some : ∀ m, Kept p H layout sp g depth I start first [(592, 8, link)] 0 m →
      readLE m (vm + 424) 8 ≠ 0) :
    CheckedArrives p s fun u => Runs (here + word 519) sp g u ∧
      Kept p H layout sp g depth I start first [(592, 8, link)] 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 592 584 464 [(592, 8, link)]
  have full := some _ k
  simp only [r6]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by simpa using full)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, k⟩

/-- The function stores the error and asks for its conversion. -/
theorem fills : Fills here btcdAMD64OpCheckMultiSig layout 519 581 560 := by
  intro p H sp g link depth cost I start first s code user deep k run
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 560 8 (67) rfl
  go_step text run []
  go_put user code k text 568 8 (0xae91e0) rfl
  go_step text run []
  go_put user code k text 576 8 (83) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The function returns the error. -/
theorem ends (k : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 581) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 600) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 592 8 link
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨k.get user 584 8 (by decide), k.get user 592 8 (by decide),
    by rwa [show readLE s.mem (sp + 592#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end MultisigTap

variable {j : Job} {lib : Library} {d : Nat} {op : UInt8}

/-- opcodeCheckMultiSig follows its rule in a tapscript: it fails. -/
theorem checkMultiSig_refuses (tap : j.ctx.sigVersion = .tapscript)
    (known : ∀ I m, j.extra I m → Linked j.p I m (here, btcdAMD64OpCheckMultiSig))
    (error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 600 + d ≤ j.need)
    (fee : j.H.charge 24 ≤ j.fee) :
    Follows j lib btcdAMD64OpCheckMultiSigBase op (checkMultiSig j.ctx false) := by
  intro v s name e
  have g := e.given
  have user := e.user
  have code := known _ _ g.extra
  have error := error _ _ g.extra
  have room : j.fee ≤ j.H.room s.mem := g.enough
  have area : j.need ≤ v.a.depth ∧ v.a.top = 48 := g.area
  have engine := g.holds.engine
  have base : v.a.sp - word 592 + word 592 = v.a.sp := BitVec.sub_add_cancel _ _
  have k0 := Kept.under (L := layout) (d := j.need - 592) g.frame
    (show 592 + (j.need - 592) ≤ v.a.depth by omega) (show 8 + 40 ≤ v.a.top by omega) (by decide)
  have mode := g.mode
  rw [tap] at mode
  have wide {l : Segwit.Fields} {cost : Nat} {m : Memory}
      (k : Kept j.p j.H layout (v.a.sp - word 592) v.g (j.need - 592) v.I s.mem s.mem l cost m)
      (le : cost ≤ j.fee) : GoSpent j.H v.a.sp (slots v.a.sp ::
        cells j.pl v.conds v.room j.ctx.sigVersion) j.fee s.mem m :=
    (k.over g.frame (show 592 ≤ v.a.depth by omega)).wider (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _) le
  refine Served.block (MultisigTap.stops (vm := j.pl.vm) k0 code user
    (by rw [base]; exact e.run) e.args.2.2.2.2 (user.read (engine.read.field 424 8
      (by decide))) fun m k => ?_) fun u ⟨run, k⟩ => ?_
  · have quiet := g.holds.quiet g.frame area.2.ge (wide k (Nat.zero_le _)) (j.pl.vm + 424, 8)
      (by simp [stillWords])
    exact ((read_first quiet (engine.read.field 424 8 (by decide)).1 (k := 8) (by decide)).trans
      engine.tap).trans_ne mode.1
  refine fail_fill error code user MultisigTap.fills (by decide) (by omega) (by decide) k run
    (by omega) fun t run k => ?_
  refine Served.block (MultisigTap.ends k code user e.canonical run) fun w ⟨run, err, mem⟩ => .done
    ⟨?_, ?_⟩
  · have up : v.a.sp - word 592 + word 600 = v.a.sp + 8 := by
      rw [show word 600 = word 592 + 8 by decide, ← BitVec.add_assoc, base]
    rw [up] at run
    unfold Back
    rwa [e.run.stack, e.run.thread]
  have bad : ∃ err, checkMultiSig j.ctx false v.st = .error err := by
    unfold checkMultiSig
    rw [tap]
    exact ⟨_, rfl⟩
  obtain ⟨_, bad⟩ := bad
  rw [bad]
  refine ⟨?_, by dsimp only; rw [err]; decide⟩
  rw [mem]
  exact wide k (by omega)

end BtcLean.Impl.ISA.X86.Loop
