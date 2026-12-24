import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoCalls
import BtcLean.Impl.ISA.X86.HashDriverReset

/-!
  # The call of the digest's Reset on x86-64

  Reset stores the initial chaining value and clears the counters. It uses no
  stack, so the caller keeps its frame.

  Checked claims:
  * A zero object holds the empty stream after the return.
  * The method writes only the object.
-/

namespace BtcLean.Impl.ISA.X86.ShaReset

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.HashDriver (resetMemory resetMemory_changes resetInitial)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g ret d : Word} {depth top : Nat} {I : Word → Prop}
  {start m : Memory} {s : State} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The return through the stack word. -/
private theorem finish (mapped : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset m)
    (ex : UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size)
    (read : UserSpan p.readable (r 4) 8) (back : readLE m (r 4) 8 = ret)
    (canonical : ret.toNat < 2 ^ 47) :
    CheckedArrives p ⟨btcdAMD64ShaResetBase + 123, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.regs 4 = r 4 + 8 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
        t.regs 47 = r 47 ∧ t.mem = m) := by
  x86_block mapped
  exact ⟨read, by rw [back]; exact canonical, back⟩

/-- Reset runs from its entry to its return. -/
theorem run (code : Linked p I start (btcdAMD64ShaResetBase, btcdAMD64ShaReset))
    (user : Canonical p) (h : Calls btcdAMD64ShaResetBase ret sp g s)
    (frame : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem) (deep : 8 ≤ depth)
    (arg : s.regs 0 = d) (own : GoOwned p H ⟨sp, depth, top⟩ I d 120 s.mem)
    (zero : ∀ i, i < 120 → s.mem (d + word i) = 0) :
    CheckedArrives p s fun t => Runs ret sp g t ∧ Changes [(d, 120)] s.mem t.mem ∧
      ShaStream.At t.mem d [] := by
  subst arg
  obtain ⟨⟨upc, usp, ug, u46, u47⟩, link, canonical⟩ := h
  have text := code.now frame
  have read := user.read own.read
  have write := user.write own.write
  obtain ⟨pc, r, fl, m', fs⟩ := s
  obtain rfl : pc = _ := upc
  obtain ⟨start', ⟨pa, ra, fa, ma, sa⟩, one, apc, ar, -, am⟩ :=
    Execute.resetSHA256 (r := r) (f := fl) (fs := fs) text code.1 read (zero 112 (by decide))
  obtain rfl : pa = _ := apc
  obtain rfl : ra = _ := ar
  obtain rfl : ma = _ := am
  obtain ⟨-, ⟨pb, rb, fb, mb, sb⟩, two, bpc, b4, -, b14, -, b46, b47, b0, bm⟩ :=
    Execute.resetStore (r := ra) (f := fa) (fs := sa) text code.1 write
  obtain rfl : pb = _ := bpc
  have text2 := mapped_after two text code.1
  obtain ⟨-, ⟨pc, rc, fc, mc, sc⟩, three, cpc, cr, -, cm⟩ :=
    Execute.resetCounters (r := rb) (f := fb) (fs := sb) text2 code.1 (by
      rw [show rb 0 = _ from b0]
      exact write) (b46.trans u46) (b47.trans u47)
  obtain rfl : pc = _ := cpc
  obtain rfl : rc = _ := cr
  have done : mc = resetMemory ma (ra 0) := by
    rw [show mc = _ from cm, show mb = _ from bm, show rc 0 = _ from b0]
    rfl
  have stack : rc 4 = sp - 8 := b4.trans usp
  have away : DisjointRead (ra 0) 120 (sp - 8) 8 := by
    have deepest := frame.callee (k := 8) (d := 0) (top := 8) deep (by dsimp only; omega) rfl
    have inner := own.callee frame (k := 8) (d := 0) (top := 8) deep (by dsimp only; omega)
    have gap := inner.frame deepest (off := 0) (l := 8) (Nat.le_refl 8)
    rw [show (StackArea.callee ⟨sp, depth, top⟩ 8 0 8).sp + word 0 = sp - 8 from
      BitVec.add_zero _] at gap
    exact gap.flip
  have back : readLE mc (rc 4) 8 = ret := by
    rw [stack, done, (resetMemory_changes _ _).read (.single away)]
    exact link
  obtain ⟨-, t, four, tpc, t4, t14, t46, t47, tm⟩ :=
    finish (r := rc) (f := fc) (fs := sc) (mapped_after three text2 code.1) code.1 (by
      rw [stack]
      exact user.read (frame.held.low (k := 8) (n := 8) frame.held.read deep
        (by dsimp only; omega))) back canonical
  refine ⟨start', t, ((one.trans two).trans three).trans four, ⟨tpc, ?_, t14.trans (b14.trans ug),
    t46.trans (b46.trans u46), t47.trans (b47.trans u47)⟩, ?_, ?_⟩
  · rw [t4, stack, BitVec.sub_add_cancel]
  · rw [tm, done]
    exact resetMemory_changes _ _
  rw [tm, done]
  exact .of_initial (resetInitial zero)

end BtcLean.Impl.ISA.X86.ShaReset
