import BtcLean.Impl.ISA.LoopEntry
import BtcLean.Impl.ISA.RV64.LoopWrapperCode
import BtcLean.Impl.ISA.RV64.LoopRounds

/-!
  # The call of btcd's Execute on RV64

  Checked claims:
  * Execute and the loop open their frames, and the loop calls Step with the
    state that the caller of Execute left.
  * What the loop returns goes back to the caller of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new puts_old)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- A caller calls Execute at the place `w`. The stack pointer of `w` is the one
of the loop, which is 40 bytes lower than the caller's. The word `link` is the
return address in the caller. -/
structure Called (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Execute. -/
  pc : s.pc = btcdRV64ExecuteBase
  /-- The return address. -/
  back : s.regs 1 = link
  /-- The stack pointer. -/
  stack : s.regs 2 = w.a.sp + word 40
  /-- The goroutine. -/
  thread : s.regs 27 = w.g
  /-- The engine. -/
  self : s.regs 10 = j.pl.vm
  /-- There is no callback for a debugger. -/
  callback : readLE s.mem (j.pl.vm + 432) 8 = 0
  /-- The memory holds the state of the rule. -/
  ready : Ready (j.under 256) w s.mem

variable {j : Job} {w : Turn} {link : Word} {s : State} {m : Memory} {cost : Nat}

/-- Execute calls the loop, and the loop calls Step. -/
theorem Called.starts (h : Called j w link s)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (loop : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 48 ≤ w.a.top) :
    CheckedArrives j.p s fun t =>
      Round j w (btcdRV64ExecuteBase + word 60) t ∧ Changes [(w.a.sp, 40)] s.mem t.mem ∧
        readLE t.mem (w.a.sp + word 24) 8 = link := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨rfl, back, stack, thread, self, callback, ready⟩ := h
  dsimp only at back stack thread self callback ready ⊢
  have f := ready.frame
  have floor := f.held.deep
  have deep : j.need + 256 ≤ w.a.depth := ready.area.1
  have area : Span j.p.writable w.a.sp w.a.top := by
    have := f.held.base f.held.write
    exact ⟨by have := this.1; omega, fun i hi => this.2 i (by omega)⟩
  have bound : (readLE m (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := f.bound
  have guard : DataAccess j.p.readable (w.g + 16) 8 := ⟨f.guard.1, f.guard.2.1⟩
  have nat (k : Nat) (lt : k < w.a.top) : (w.a.sp + word k).toNat = w.a.sp.toNat + k := by
    have := area.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have lined := f.aligned
  have code := own _ _ ready.extra
  have up : w.a.sp + word 40 = w.a.sp + word 24 + 16 := by rw [BitVec.add_assoc]; rfl
  refine Stepping.arrives (Wrapper.opened code.2.2 code.1 (stack.trans up)
    (by rw [thread]; exact guard) (by rw [thread, ← up, nat 40 (by omega)]; omega)
    (area.field 24 16 (by omega)) (by rw [nat 24 (by omega)]; omega))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 self1 mem1
  subst pc1
  replace mem1 : m1 = puts m w.a.sp [(24, 8, link), (24, 8, link)] := by
    rw [mem1, back]
    simp only [puts, BitVec.add_zero, word]
  have writes1 : Changes [(w.a.sp, 40)] m m1 := by
    rw [mem1]
    have := puts_changes (m := m) (sp := w.a.sp) (parts := [(0, 40)])
      (l := [(24, 8, link), (24, 8, link)]) rfl
    simpa [word] using this
  have off {heap : Memory} (writes : Changes [(w.a.sp, 40)] m heap) :
      ∀ x, w.a.Off x → heap x = m x := fun x away => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_base away (by omega)
  have ready1 : Ready (j.under 256) w m1 := ready.area_kept (off writes1)
  have code1 := own _ _ ready1.extra
  have e1 : Engine j.p w.I j.ctx j.pl m1 := ready1.holds.engine
  have none : readLE m1 (j.pl.vm + 432) 8 = 0 := by
    have span : Span w.I (j.pl.vm + 432) 8 := e1.fixed (j.pl.vm + 432, 8) (by simp [fixedWords])
    refine (read_first (fun x hit => ?_) span.1 le_rfl).trans callback
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact off writes1 _ (f.off _ (span.2 o lt))
  refine Stepping.arrives (Wrapper.calls code1.2.2 code1.1 (self1.trans self) e1.read e1.lined.1
    (version _ _ ready1.extra) none) fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, self2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 self2 mem2
  subst pc2 mem2
  have code2 := loop _ _ ready1.extra
  have thread2 : r2 27 = w.g := g2.trans (g1.trans thread)
  refine Stepping.arrives (Rounds.opened code2.2.2 code2.1 ((sp2.trans sp1).trans rfl)
    (by rw [thread2]; exact guard) (by
      rw [thread2]
      have : (readLE m2 (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := ready1.frame.bound
      rw [show w.a.sp + 24 = w.a.sp + word 24 from rfl, nat 24 (by omega)]
      omega) ⟨by have := area.1; omega, fun i hi => area.2 i (by omega)⟩ lined)
    fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, self3, mem3⟩ => ?_
  dsimp only at pc3 link3 sp3 g3 self3 mem3
  subst pc3
  rw [link2, self2] at mem3
  have all : m3 = puts m w.a.sp [(24, 8, link), (24, 8, link),
      (0, 8, btcdRV64ExecuteBase + word 60), (0, 8, btcdRV64ExecuteBase + word 60),
      (32, 8, j.pl.vm)] := by
    rw [mem3, mem1]
    rfl
  have writes3 : Changes [(w.a.sp, 40)] m m3 := by
    rw [all]
    have := puts_changes (m := m) (sp := w.a.sp) (parts := [(0, 40)])
      (l := [(24, 8, link), (24, 8, link), (0, 8, btcdRV64ExecuteBase + word 60),
        (0, 8, btcdRV64ExecuteBase + word 60), (32, 8, j.pl.vm)]) rfl
    simpa [word] using this
  refine ⟨_, .refl, ⟨rfl, link3, sp3, g3.trans thread2, self3.trans self2,
    ready.area_kept (off writes3), ?_⟩, writes3, ?_⟩
  · dsimp only
    rw [all]
    refine ⟨?_, puts_new rfl⟩
    have := puts_new (m := m) (sp := w.a.sp) (off := 0) (v := btcdRV64ExecuteBase + word 60)
      (l := [(24, 8, link), (24, 8, link), (0, 8, btcdRV64ExecuteBase + word 60),
        (0, 8, btcdRV64ExecuteBase + word 60), (32, 8, j.pl.vm)]) rfl
    rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
  · dsimp only
    rw [all]
    exact puts_new rfl

end BtcLean.Impl.ISA.RV64.Loop
