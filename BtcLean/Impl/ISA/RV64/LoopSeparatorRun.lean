import BtcLean.Impl.ISA.LoopSeparator
import BtcLean.Impl.ISA.RV64.LoopNumber

/-!
  # OP_CODESEPARATOR on RV64

  The dispatcher handles OP_CODESEPARATOR itself. It stores the position after
  the opcode, and in a tapscript also the number of the opcode.

  Checked claim: the dispatcher does what the Script rule says for this opcode,
  in every kind of script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode SigVersion)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library}

/-- The dispatcher moves the separator. -/
theorem dispatch_separator (known : ∀ I m, j.extra I m → Dispatches j.p I m) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 171 := by
  refine dispatch_inline known (off := 2630) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  have self := (regs.same (by rw [op]; decide) (by rw [op]; decide)).1
  have low : Given j (v.lower 104) m := given.lower (fun _ _ => rfl) rfl
  have done := low.separate (by change Opcode.ofByte v.op = _; rw [op]; decide)
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  obtain ⟨next, fits⟩ : readLE m (j.pl.vm + 204) 4 = word v.next ∧ v.next ≤ j.ctx.script.length :=
    given.next
  obtain ⟨place, before⟩ : readLE m (j.pl.vm + 208) 4 = word v.st.opcodePosition ∧
    v.st.opcodePosition < v.next := given.position
  have size := engine.size.2.2
  have mode : Mode m j.pl v.op j.ctx.sigVersion := given.mode
  have own : ∀ r ∈ cells j.pl v.conds v.room j.ctx.sigVersion,
    GoOwned j.p j.H v.a v.I r.1 r.2 m := given.holds.owned
  have line : TapHolds j.p v.I j.pl.tap v.st m j.ctx.sigVersion := given.holds.tap
  have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 2630, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word 2654 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion := by
    refine region_enter (isa_region btcdRV64DispatchOpcode 2630 24).property h.code.2.2
      h.code.1 (by decide) rfl fun site eq mapped ex => ?_
    rv_block mapped
    rw [self, next, low_word (by omega)]
    have a168 : DataAccess j.p.writable (j.pl.vm + 168) 8 :=
      Spend.rvSlot engine.write engine.lined.1 (by decide) (by decide) (by decide)
    refine ⟨Spend.rvSlot engine.read engine.lined.1 (by decide) (by decide) (by decide), ?_⟩
    refine putCode mapped ex a168 fun next' => ?_
    clear mapped
    rename' next' => mapped
    have tap : readLE (store64 m (j.pl.vm + 168) (word v.next)) (j.pl.vm + 424) 8 = j.pl.tap :=
      ((Segwit.gap_disjoint (b := 168) (c := 424) (by decide) (by decide)
        (by decide)).read_store _ _).trans engine.tap
    have place' : readLE (store64 m (j.pl.vm + 168) (word v.next)) (j.pl.vm + 208) 4 =
        word v.st.opcodePosition :=
      ((Segwit.gap_disjoint (b := 168) (c := 208) (by decide) (by decide)
        (by decide)).read_store _ _).trans place
    rv_block mapped
    rw [self, tap]
    refine ⟨Spend.rvSlot engine.read engine.lined.1 (by decide) (by decide) (by decide), ?_⟩
    have which := mode.record
    by_cases zero : j.pl.tap = 0
    · rw [zero, ite_eq_left (by decide)]
      subst eq
      refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
      have other : j.ctx.sigVersion ≠ .tapscript := fun tap => which.mpr tap zero
      revert other
      cases j.ctx.sigVersion <;> simp [separated]
    · have tap3 := which.mp zero
      rw [ite_eq_right (by simpa using zero)]
      rv_block mapped
      rw [self, place', low_word (by omega)]
      rw [tap3] at line own
      have field := own (j.pl.tap + 24, 4) (by simp [cells, tapWords])
      have a24 : DataAccess j.p.writable (j.pl.tap + 24) 4 := by
        refine ⟨?_, field.write⟩
        have := field.write.1
        have := line.1
        rw [BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl]
        omega
      refine ⟨Spend.rvSlot engine.read engine.lined.1 (by decide) (by decide) (by decide), a24,
        _, .refl, ?_, rfl, rfl, ?_⟩
      · subst eq
        rfl
      · rw [tap3]
        rfl
  refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  have code1 := (known _ _ (j.steady _ _ _ m1 given.extra fun x own => ⟨own, by
    rw [mem1]
    exact ((low.holds.inputs (J := v.I) low.frame low.area.2.ge done.spent) x own).2⟩)).code
  refine .block (nil_run (by decide +kernel) code1.2.2 code1.1)
    fun t ⟨pc2, sp2, g2, nil, mem2⟩ => .done ?_
  exact .lower (by decide +kernel) pc2 (sp2.trans (sp1.trans sp)) (g2.trans (g1.trans g))
    (mem2.trans mem1) given (nil ▸ done)

end BtcLean.Impl.ISA.RV64.Loop
