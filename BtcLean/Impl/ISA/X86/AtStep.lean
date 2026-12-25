import BtcLean.Impl.ISA.LoopScratch
import BtcLean.Impl.ISA.LoopStepped
import BtcLean.Impl.ISA.X86.LoopEvery
import BtcLean.Impl.ISA.X86.LoopExecute
import BtcLean.Impl.ISA.X86.LoopStepCode
import BtcLean.Impl.ISA.X86.LoopToken

/-!
  # The record `AtStep`

  The state at the entry of Step.

  Checked claims:
  * With the function proofs executeOpcode does so.
  * The CALL stores its return address below the frame.
  * A word of the frame as the callee sees it.
  * Step reads the next opcode.
  * A block of Step with an error value returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new puts_old)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Published SliceHeader record word)
open BtcLean.Script (ScriptError Token)

set_option maxRecDepth 65536

/-- executeOpcode does what the Script rule says at every visit. -/
def Executing (j : Job) (lib : Library) : Prop :=
  ∀ (v : Visit) (s : State), AtExecute j v s → Served j.p lib (fun t => Back s t ∧
    After j v s.mem (fetchRule j.ctx v) (t.regs 0) t.mem) s

/-- With the function proofs executeOpcode does so. -/
theorem execute_every {j : Job} {lib : Library} {d : Nat} (h : Obligations j lib d)
    (code : ∀ I m, j.extra I m → Executes j.p I m) : Executing (j.under 192) lib :=
  fun _ _ e => execute_runs (j := j.under 112) (d := d) ⟨fun I m x => ⟨code I m x, h.error I m x⟩,
    by have := h.deep; change d ≤ j.need + 112; omega, h.message⟩ (dispatch_every h) e

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {s : State} {t : Token}
  {rest : List UInt8} {link vm sp : Word}

/-- The words that Step keeps in its frame while it calls: the address of the
tokenizer record, the link, and the engine in its argument slot. -/
def Keeps (link vm sp : Word) (m : Memory) : Prop :=
  readLE m (sp - word 248 + word 248) 8 = link ∧
    readLE m (sp - word 248 + word 232) 8 = vm + 176 ∧
    readLE m (sp - word 248 + word 256) 8 = vm

/-- The state at the entry of Step. -/
structure AtStep (j : Job) (w : Turn) (s : State) : Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Runs btcdAMD64EngineStepBase w.a.sp w.g s
  /-- The return address is canonical. -/
  canonical : (readLE s.mem w.a.sp 8).toNat < 2 ^ 47
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The argument is the engine. -/
  self : s.regs 0 = j.pl.vm
  /-- The memory is ready for the next opcode. -/
  ready : Ready (j.under 256) w s.mem

namespace Stepping

/-- The CALL stores its return address below the frame. -/
theorem under (sp : Word) : sp - word 248 - 8 = sp - word 256 := BitVec.sub_sub _ _ _

/-- A word of the frame as the callee sees it. -/
theorem over (sp : Word) (k : Nat) : sp - word 248 + word k = sp - word 256 + word (8 + k) := by
  rw [word, word, word, word, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 k = x
  bv_decide

/-- Step reads the next opcode. -/
theorem fetches (h : AtStep j w s) (deep : 368 ≤ w.a.depth)
    (few : j.pl.count < 2 ^ 63) (code : ∀ I m, j.extra I m → StepCode j.p I m)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest)) :
    CheckedArrives j.p s fun u =>
      Runs (btcdAMD64EngineStepBase + word 165) (w.a.sp - word 248) w.g u ∧ u.regs 0 = 1 ∧
        Keeps (readLE s.mem w.a.sp 8) j.pl.vm w.a.sp u.mem ∧
        GoSpent j.H w.a.sp (nextWords w.a.sp j.pl.vm) 0 s.mem u.mem ∧
        Published s.mem u.mem (j.pl.vm + 176) j.pl.text btcdAMD64Slot btcdAMD64OpcodesBase
          btcdAMD64SuccessBase btcdAMD64Barrier j.ctx.script w.pos j.pl.cap t rest ∧
        SliceHeader u.mem (j.pl.vm + 176) j.pl.text w.pos j.pl.cap t := by
  obtain ⟨run, canonical, user, self, h⟩ := h
  obtain ⟨_, r, fl, m, fs⟩ := s
  obtain ⟨rfl, stack, thread, low, high⟩ := run
  dsimp only at stack thread low high canonical self h ⊢
  have f := h.frame
  have top : 16 ≤ w.a.top := h.area.2
  have floor := f.held.deep
  have fr := f.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega) (by omega) rfl
  have up : w.a.sp = w.a.sp - word 248 + 248 := (BitVec.sub_add_cancel _ _).symm
  have base : (w.a.sp - word 248).toNat = w.a.sp.toNat - 248 := StackArea.below_nat (by omega)
  have area : Span j.p.writable (w.a.sp - word 248) 264 := fr.held.base fr.held.write
  have c0 := code _ _ h.extra
  have bound : (readLE m (w.g + 16) 8).toNat + w.a.depth ≤ w.a.sp.toNat := f.bound
  have hole : UserSpan j.p.writable (w.a.sp - word 248 - 8) 8 := by
    rw [under]
    exact user.write (f.held.low (k := 256) (n := 8) f.held.write (by omega) (by omega))
  refine arrives_bind (opened (sp := w.a.sp - word 248) c0.step.2.2 c0.step.1 (user.write area)
    (stack.trans up) (by rw [thread]; exact user.read f.guard.2.1) (by
      rw [thread, BitVec.toNat_add, base, show (128 : Word).toNat = 128 from rfl]
      have := w.a.sp.isLt
      omega)) fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, same1, mem1⟩ => ?_
  dsimp only at pc1 sp1 same1 mem1
  subst pc1
  have same (k : Nat) (far : k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 12) : r1 k = r k :=
    same1 k far.1 far.2.1 far.2.2
  have parts {l : List (Nat × Nat × Word)}
      (cover : Segwit.covers [(0, 248), (256, 8)] l = true) :
      Changes [(w.a.sp - word 248, 248), (w.a.sp + word 8, 8)] m
        (puts m (w.a.sp - word 248) l) := by
    have := puts_changes (m := m) (sp := w.a.sp - word 248) cover
    simp only [List.map_cons, List.map_nil] at this
    rwa [show w.a.sp - word 248 + word 0 = w.a.sp - word 248 from BitVec.add_zero _,
      show w.a.sp - word 248 + word 256 = w.a.sp + word 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
  have first : Changes [(w.a.sp - word 248, 248), (w.a.sp + word 8, 8)] m m1 := by
    rw [mem1]
    exact parts rfl
  obtain ⟨_, h1, _, _, x1⟩ := h.scratch (k := 248) (by omega) first
  have c1 := code _ _ x1
  have e1 : Engine j.p w.I j.ctx j.pl m1 := h1.engine
  refine arrives_bind (asks c1.step.2.2 c1.step.1 user ⟨rfl, sp1,
    (same 14 (by decide)).trans thread, (same 46 (by decide)).trans low,
    (same 47 (by decide)).trans high⟩
    ((same 0 (by decide)).trans self) e1.read e1.index.1 e1.scripts.2 e1.index.2 few
    (user.write area) hole) fun u ⟨enters, self2⟩ => ?_
  have all : puts m1 (w.a.sp - word 248) [(232, 8, j.pl.vm + 176)] =
      puts m (w.a.sp - word 248) [(240, 8, r 5), (256, 8, r 0), (232, 8, j.pl.vm + 176)] := by
    rw [mem1]
    rfl
  have mem2 : u.mem = storeLE 8 (puts m (w.a.sp - word 248) [(240, 8, r 5), (256, 8, r 0),
      (232, 8, j.pl.vm + 176)]) (w.a.sp - word 256) (btcdAMD64EngineStepBase + word 165) := by
    rw [enters.2, all, under]
  have inner : Changes [(w.a.sp - word 256, 256), (w.a.sp + word 8, 8)] m u.mem := by
    have low' := w.a.sp.isLt
    refine Changes.trans (fun x away => parts rfl x fun q mem => ?_) (by
      rw [mem2]
      exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have far := away _ (.head _)
      have := x.isLt
      dsimp only at far ⊢
      have deep' : (w.a.sp - word 256).toNat = w.a.sp.toNat - 256 := StackArea.below_nat (by omega)
      rw [BitVec.toNat_sub, deep'] at far
      rw [BitVec.toNat_sub, base]
      omega
    · exact away _ (.tail _ (.head _))
  obtain ⟨f2, h2, token2, number2, x2⟩ := h.scratch (k := 256) (by omega) inner
  have keeps2 : Keeps (readLE m w.a.sp 8) j.pl.vm w.a.sp u.mem := by
    have miss (off : Nat) (fits : off + 8 ≤ 264) :
        readLE u.mem (w.a.sp - word 248 + word off) 8 =
          readLE (puts m (w.a.sp - word 248) [(240, 8, r 5), (256, 8, r 0),
            (232, 8, j.pl.vm + 176)]) (w.a.sp - word 248 + word off) 8 := by
      rw [mem2, over]
      refine DisjointRead.read_store ?_ _ _
      have := Segwit.gap_disjoint (sp := w.a.sp - word 256) (b := 0) (k := 8) (c := 8 + off)
        (n := 8) (by omega) (by omega) (by omega)
      rwa [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at this
    refine ⟨((miss 248 (by decide)).trans (puts_old rfl)).trans ?_,
      (miss 232 (by decide)).trans (puts_new rfl),
      ((miss 256 (by decide)).trans (puts_new rfl)).trans self⟩
    exact congrArg (readLE m · 8) (BitVec.sub_add_cancel _ _)
  have c2 := code _ _ x2
  have e2 : Engine j.p w.I j.ctx j.pl u.mem := h2.engine
  have fr2 := f2.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega) (by omega) rfl
  have own2 : GoOwned j.p j.H (w.a.callee 248 (w.a.depth - 248) 264) w.I (j.pl.vm + 176) 112
      u.mem := h2.steps.2.callee f2 (by omega) (by omega)
  have area2 : Span j.p.writable (w.a.sp - word 248) 264 := area
  refine arrives_mono (c2.finds (ret := btcdAMD64EngineStepBase + word 165) user fr2
    (by change 120 ≤ w.a.depth - 248; omega) (by change 16 ≤ 264; decide) e2 own2 token2 lt read
    enters.1 (by
      rw [enters.2]
      exact Scan.read_eight _ _ _) (by decide) self2) fun t ⟨run3, yes, writes, done, slice⟩ => ?_
  refine ⟨run3, yes, ?_, ?_, ?_, slice⟩
  · have keep (off : Nat) (fits : off + 8 ≤ 264) (away : 8 ≤ off) :
        readLE t.mem (w.a.sp - word 248 + word off) 8 =
          readLE u.mem (w.a.sp - word 248 + word off) 8 := by
      refine writes.read fun q mem => ?_
      simp only [tokenWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · intro i hi
        change 120 ≤ (w.a.sp - word 248 + word off + BitVec.ofNat 64 i -
          (w.a.sp - word 248 - word 120)).toNat
        have := w.a.sp.isLt
        have := area2.1
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
          base, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · have := Segwit.gap_disjoint (sp := w.a.sp - word 248) (b := 0) (k := 8) (c := off)
          (n := 8) (by omega) (by omega) (by omega)
        rwa [show w.a.sp - word 248 + word 0 = w.a.sp - word 248 from BitVec.add_zero _] at this
      · intro i hi
        have := (own2.frame fr2 (off := off) (l := 8) fits).flip i hi
        dsimp only at this ⊢
        exact Nat.le_trans (by decide) this
    exact ⟨(keep 248 (by decide) (by decide)).trans keeps2.1,
      (keep 232 (by decide) (by decide)).trans keeps2.2.1,
      (keep 256 (by decide) (by decide)).trans keeps2.2.2⟩
  · refine h.tokenized (k := 368) deep fun x away => ?_
    have := x.isLt
    have := w.a.sp.isLt
    have low := away (w.a.sp - word 368, 368) (.head _)
    have slot := away (w.a.sp + word 8, 8) (.tail _ (.head _))
    have tok := away (j.pl.vm + 176, 88) (.tail _ (.tail _ (.head _)))
    dsimp only at low
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at low
    refine (writes x fun q mem => ?_).trans (inner x fun q mem => ?_)
    · simp only [tokenWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · change 120 ≤ (x - (w.a.sp - word 248 - word 120)).toNat
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega), base]
        omega
      · change 8 ≤ (x - (w.a.sp - word 248)).toNat
        rw [BitVec.toNat_sub, base]
        omega
      · exact tok
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · dsimp only
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
        omega
      · exact slot
  · have at_ : j.pl.vm + 176 + 32 = j.pl.vm + 208 := by
      rw [BitVec.add_assoc]
      rfl
    unfold Published at done ⊢
    rw [at_] at done ⊢
    rwa [show readLE u.mem (j.pl.vm + 208) 4 = readLE m (j.pl.vm + 208) 4 from number2] at done

/-- The state after an error of Step. The word `link` is the return address. -/
def Refused (sp g link : Word) (t : State) : Prop :=
  Runs link (sp + 8) g t ∧ t.regs 3 ≠ 0

/-- A block of Step with an error value returns an error. -/
theorem fails {a : StackArea} {g : Word} {I : Word → Prop} {off next d : Nat} {p : Permissions}
    {H : GoHeap} (step : Linked p I s.mem (btcdAMD64EngineStepBase, btcdAMD64EngineStep))
    (error : ErrorCode p lib H d I s.mem) (user : Canonical p) (f : GoFrame p H a g I s.mem s.mem)
    (deep : 256 + d ≤ a.depth) (top : 16 ≤ a.top)
    (fills : Fills btcdAMD64EngineStepBase btcdAMD64EngineStep stepLayout off next 208)
    (ends : Ends next) (low : (btcdAMD64EngineStepBase + word next).toNat < 2 ^ 47)
    (run : Runs (btcdAMD64EngineStepBase + word off) (a.sp - word 248) g s)
    (canonical : (readLE s.mem a.sp 8).toNat < 2 ^ 47) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Refused a.sp g (readLE s.mem a.sp 8) t ∧
      GoSpent H a.sp [(a.sp + word 8, 8)] (H.charge 24) s.mem t.mem) s := by
  have b := Kept.under (L := stepLayout) (d := 8 + d) f (by change 248 + (8 + d) ≤ _; omega)
    (by change 8 + 8 ≤ _; omega) rfl
  refine fail_fill error step user fills low (by omega) (by decide) b run (by omega)
    fun t run1 b1 => ?_
  refine .block (ends step user canonical b1 run1) fun u ⟨run2, bad, mem⟩ => .done ⟨⟨?_, ?_⟩, ?_⟩
  · rwa [show a.sp - word 248 + word 256 = a.sp + 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run2
  · rw [bad]
    decide
  · rw [mem]
    have := Kept.over f b1 (by change 248 ≤ _; omega)
    rwa [Nat.zero_add] at this

end Stepping

end BtcLean.Impl.ISA.X86.Loop
