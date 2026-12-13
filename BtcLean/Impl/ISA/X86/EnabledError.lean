import BtcLean.Impl.ISA.X86.Publish
import BtcLean.Impl.ISA.LiveError

/-!
  # Returning an error with an enabled write barrier on x86-64

  Checked claims:
  * From all three boxed error returns, the tokenizer installs
    the interface and returns false after a linked reservation
    with a possible flush.
  * Protected caller memory agrees with the two ordinary
    receiver stores.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {respond : State → Option State} {guard live : Word → Prop}
  {machine p start limit : Word}

/-- With the barrier enabled, the caller records the boxed pointer and
overwritten pointer, installs the interface and returns false. The
reservation preserves the designated live data. -/
theorem returns_error_enabled (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure) (tok ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (objLive : Span guard tok 88)
    (code : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (link : Span guard (sp - 8) 8) (back : Span guard sp 8)
    (low : r 46 = 0) (high : r 47 = 0)
    (ready : Available false respond guard live machine p start limit
      (store64 m (tok + 72) btcdAMD64ErrorITabBase) (frame sp) (r 14)
      (Pair.link (.failure why)) fs) :
    Run (Barrier.FlushCall respond) ⟨afterBox why, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧
      t.regs 47 = 0 ∧ t.regs 0 = 0 ∧
      HasError t.mem tok btcdAMD64ErrorITabBase (r 0) ∧
      Keeps guard (setError m tok btcdAMD64ErrorITabBase (r 0)) t.mem) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdAMD64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨⟨pc, cur, flags, heap, base⟩, path, branch, mem, rsp, g, tok', obj, seg, lo, hi⟩ :=
    testError r f m fs why tok sp mapped text stack receiver flag
  dsimp only at branch mem rsp g tok' obj seg lo hi
  rw [ite_eq_right enabled] at branch
  subst pc heap base
  obtain ⟨⟨basePC, u, flags2, out, fs2⟩, run, atStore, preserved, _, regs, tls, l, h⟩ :=
    Pair.log cur flags _ fs (.failure why) first code (lo.trans low) (hi.trans high)
      (by intro eq; cases eq)
      (by rw [rsp, g]; exact ready)
  dsimp only at atStore preserved regs tls l h
  subst basePC fs2
  have stack' : u 4 = frame sp := (regs 4 (by decide) (by decide)).trans rsp
  have thread : u 14 = r 14 := (regs 14 (by decide) (by decide)).trans g
  have recv : u 12 = tok := (regs 12 (by decide) (by decide)).trans tok'
  have value : u 0 = r 0 := (regs 0 (by decide) (by decide)).trans obj
  have next := finishError u flags2 out fs why tok ra sp bp (preserved.mapped code first)
    text slot ret stack' ((preserved.read link).trans
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved))
    ((preserved.read back).trans (((ret.storeField 72 8 (by decide)).read_store _ _).trans
      caller)) recv
  apply WithCalls.prepend ((Through.native path).trans run)
  apply WithCalls.map (run_of_finishes next)
  rintro t ⟨exit, endSP, endBP, goroutine, seg, z, w, no, final⟩
  rw [value] at final
  refine ⟨exit, endSP, endBP, goroutine.trans thread, seg, z.trans l, w.trans h, no, ?_⟩
  rw [final]
  have same := preserved.store 8 (tok + 80) (r 0)
  have value := has_error m tok btcdAMD64ErrorITabBase (r 0) (by decide)
  exact ⟨⟨(same.read (objLive.field 72 8 (by decide))).trans value.1, value.2.1,
    (same.read (objLive.field 80 8 (by decide))).trans value.2.2⟩, same⟩

end BtcLean.Impl.ISA.X86.Next
