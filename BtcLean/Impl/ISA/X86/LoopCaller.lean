import BtcLean.Impl.ISA.LoopEntry
import BtcLean.Impl.ISA.X86.LoopRounds
import BtcLean.Impl.ISA.X86.LoopWrapperCode

/-!
  # The call of btcd's Execute on x86-64

  Checked claims:
  * Execute and the loop open their frames, and the loop calls Step with the
    state that the caller of Execute left.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new puts_old)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- A caller calls Execute at the place `w`. The stack pointer of `w` is the one
at the entry of Step, which is 56 bytes lower than the one at the entry of
Execute. The word `link` is the return address in the caller. -/
structure Called (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Execute. -/
  run : Runs btcdAMD64ExecuteBase (w.a.sp + word 56) w.g s
  /-- The return address. -/
  back : readLE s.mem (w.a.sp + word 56) 8 = link
  /-- It is canonical. -/
  canonical : link.toNat < 2 ^ 47
  /-- The engine. -/
  self : s.regs 0 = j.pl.vm
  /-- There is no callback for a debugger. -/
  callback : readLE s.mem (j.pl.vm + 432) 8 = 0
  /-- The memory holds the state of the rule. -/
  ready : Ready (j.under 256) w s.mem

variable {j : Job} {w : Turn} {link : Word} {s : State} {m : Memory} {cost : Nat}

/-- Execute calls the loop, and the loop calls Step. -/
theorem Called.starts (h : Called j w link s) (user : Canonical j.p)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (loop : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top) :
    CheckedArrives j.p s fun t =>
      Round j w (btcdAMD64ExecuteBase + word 48) t ∧ Changes [(w.a.sp, 56)] s.mem t.mem ∧
        readLE t.mem (w.a.sp + word 56) 8 = link := by
  have f := h.ready.frame
  have floor := f.held.deep
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have area (off n : Nat) (le : off + n ≤ w.a.top) :
      UserSpan j.p.writable (w.a.sp + word off) n := user.write (f.held.high f.held.write le)
  have bound : (readLE s.mem (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := f.bound
  have guard : UserSpan j.p.readable (w.g + 16) 8 := user.read f.guard.2.1
  have high : w.a.sp.toNat + w.a.top ≤ 2 ^ 64 := by
    have := (f.held.base f.held.write).1
    omega
  have nat (k : Nat) (lt : k < w.a.top) : (w.a.sp + word k).toNat = w.a.sp.toNat + k := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have off {heap : Memory} (writes : Changes [(w.a.sp, 56)] s.mem heap) :
      ∀ x, w.a.Off x → heap x = s.mem x := fun x away => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_base away (by omega)
  have at_ (a b : Nat) : w.a.sp + word a + word b = w.a.sp + word (a + b) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have low : w.a.sp + 8 = w.a.sp + word 8 := rfl
  have base : w.a.sp + word 0 = w.a.sp := BitVec.add_zero _
  have under (a b : Nat) : w.a.sp + word (a + b) - word b = w.a.sp + word a := by
    rw [← at_, BitVec.add_sub_cancel]
  -- Execute.
  have writes1 : Changes [(w.a.sp, 56)] s.mem
      (puts s.mem (w.a.sp + word 40) [(8, 8, s.regs 5)]) := by
    have := puts_changes (m := s.mem) (sp := w.a.sp) (parts := [(0, 56)])
      (l := [(48, 8, s.regs 5)]) rfl
    simpa [puts, at_, word] using this
  have ready1 := h.ready.area_kept (off writes1)
  have code := own _ _ h.ready.extra
  have e1 : Engine j.p w.I j.ctx j.pl _ := ready1.holds.engine
  have none : readLE (puts s.mem (w.a.sp + word 40) [(8, 8, s.regs 5)]) (j.pl.vm + 432) 8 = 0 := by
    have span : Span w.I (j.pl.vm + 432) 8 := e1.fixed (j.pl.vm + 432, 8) (by simp [fixedWords])
    refine (read_first (fun x hit => ?_) span.1 le_rfl).trans h.callback
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact off writes1 _ (f.off _ (span.2 o lt))
  refine arrives_bind (Wrapper.opened (sp := w.a.sp + word 40) (vm := j.pl.vm) code.2.2 code.1
    (by rw [show (16 : Word) = word 16 from rfl, at_]; exact h.run)
    (area 40 16 (by omega)) guard (by
      rw [show (16 : Word) = word 16 from rfl, at_, nat _ (by omega)]
      change (readLE s.mem (w.g + 16) 8).toNat < _
      omega)
    (by rw [show (8 : Word) = word 8 from rfl, under 32 8]; exact area 32 8 (by omega)) h.self
    (user.read e1.read) (version _ _ ready1.extra) none) fun u ⟨⟨run1, mem1⟩, self1⟩ => ?_
  rw [show (8 : Word) = word 8 from rfl, under 32 8] at run1 mem1
  have eq1 : u.mem = puts s.mem w.a.sp
      [(48, 8, s.regs 5), (32, 8, btcdAMD64ExecuteBase + word 48)] := by
    rw [mem1]
    simp only [puts, at_]
  have writes2 : Changes [(w.a.sp, 56)] s.mem u.mem := by
    rw [eq1]
    have := puts_changes (m := s.mem) (sp := w.a.sp) (parts := [(0, 56)])
      (l := [(48, 8, s.regs 5), (32, 8, btcdAMD64ExecuteBase + word 48)]) rfl
    simpa [word] using this
  have ready2 := h.ready.area_kept (off writes2)
  have code2 := loop _ _ ready2.extra
  -- The loop.
  refine arrives_mono (Rounds.opened (sp := w.a.sp + word 8) code2.2.2 code2.1
    (by rw [show (24 : Word) = word 24 from rfl, at_]; exact run1)
    (area 8 40 (by omega)) guard (by
      have : (readLE u.mem (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := ready2.frame.bound
      rw [show (24 : Word) = word 24 from rfl, at_, nat _ (by omega)]
      omega)
    (by
      rw [show (8 : Word) = word 8 from rfl, under 0 8]
      exact area 0 8 (by omega))) fun t ⟨⟨run3, mem3⟩, self3⟩ => ?_
  rw [show (8 : Word) = word 8 from rfl, under 0 8] at run3 mem3
  have eq3 : t.mem = puts s.mem w.a.sp [(48, 8, s.regs 5),
      (32, 8, btcdAMD64ExecuteBase + word 48), (24, 8, u.regs 5), (40, 8, j.pl.vm),
      (0, 8, btcdAMD64ExecuteLoopBase + word 31)] := by
    rw [mem3, eq1, self1]
    simp only [puts, at_]
  have writes3 : Changes [(w.a.sp, 56)] s.mem t.mem := by
    rw [eq3]
    have := puts_changes (m := s.mem) (sp := w.a.sp) (parts := [(0, 56)])
      (l := [(48, 8, s.regs 5), (32, 8, btcdAMD64ExecuteBase + word 48), (24, 8, u.regs 5),
        (40, 8, j.pl.vm), (0, 8, btcdAMD64ExecuteLoopBase + word 31)]) rfl
    simpa [word] using this
  rw [base] at run3
  have back : readLE t.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31 := by
    rw [eq3]
    have := puts_new (m := s.mem) (sp := w.a.sp) (off := 0)
      (v := btcdAMD64ExecuteLoopBase + word 31)
      (l := [(48, 8, s.regs 5), (32, 8, btcdAMD64ExecuteBase + word 48), (24, 8, u.regs 5),
        (40, 8, j.pl.vm), (0, 8, btcdAMD64ExecuteLoopBase + word 31)]) rfl
    rwa [base] at this
  refine ⟨⟨⟨run3, by rw [back]; decide, user, self3.trans self1, h.ready.area_kept (off writes3)⟩,
    back, ?_, ?_⟩, writes3, ?_⟩
  · rw [eq3]
    exact puts_new rfl
  · rw [eq3]
    exact puts_new rfl
  · rw [eq3]
    exact (puts_old rfl).trans h.back

end BtcLean.Impl.ISA.X86.Loop
