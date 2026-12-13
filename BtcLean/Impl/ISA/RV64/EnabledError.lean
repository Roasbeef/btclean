import BtcLean.Impl.ISA.RV64.Publish
import BtcLean.Impl.ISA.LiveError

/-!
  # Returning an error with an enabled write barrier on RV64

  Checked claims:
  * From all three boxed error returns, the tokenizer installs
    the interface and returns false after a linked reservation
    with a possible flush.
  * Protected caller memory agrees with the two ordinary
    receiver stores.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {respond : State → Option State} {guard live : Word → Prop}
  {machine p start limit : Word}

/-- With the barrier enabled, the caller records the boxed pointer and
overwritten pointer, installs the interface and returns false. The
reservation preserves the designated live data. -/
theorem returns_error_enabled (r : Nat → Word) (m : Memory) (why : PushFailure) (tok ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead tok 88 (frame sp) 8)
    (stack : r 2 = frame sp) (saved : readLE m (frame sp) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) (receiver : readLE m (frame sp + 112) 8 = tok)
    (flag : DisjointRead tok 88 btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (objLive : Span guard tok 88)
    (code : Span guard btcdRV64NextBase btcdRV64Next.size)
    (link : Span guard (frame sp) 8)
    (tramp : Mapped btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline (store64 m (tok + 72) btcdRV64ErrorITabBase))
    (ready : Available false respond guard live machine p start limit
      (store64 m (tok + 72) btcdRV64ErrorITabBase) (frame sp) (r 27)
      (Pair.link (.failure why))) :
    Run (Barrier.FlushCall respond) ⟨afterBox why, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      HasError t.mem tok btcdRV64ErrorITabBase (r 10) ∧
      Keeps guard (setError m tok btcdRV64ErrorITabBase (r 10)) t.mem) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨⟨pc, cur, heap⟩, path, branch, mem, rsp, g, tok', obj⟩ :=
    testError r m why tok sp mapped text stack receiver flag
  dsimp only at branch mem rsp g tok' obj
  rw [ite_eq_right enabled] at branch
  subst pc heap
  obtain ⟨⟨basePC, u, out⟩, run, atStore, preserved, _, regs⟩ :=
    Pair.log cur _ (.failure why) first code tramp
      (by rw [rsp, g]; exact ready)
  dsimp only at atStore preserved regs
  subst basePC
  have stack' : u 2 = frame sp := (regs 2 (by decide) (by decide) (by decide)).trans rsp
  have thread : u 27 = r 27 := (regs 27 (by decide) (by decide) (by decide)).trans g
  have recv : u 6 = tok := (regs 6 (by decide) (by decide) (by decide)).trans tok'
  have value : u 10 = r 10 := (regs 10 (by decide) (by decide) (by decide)).trans obj
  have next := finishError u out why tok ra sp (preserved.mapped code first)
    text slot stack' ((preserved.read link).trans
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved))
    aligned recv
  apply WithCalls.prepend ((Through.native path).trans run)
  apply WithCalls.map (run_of_finishes next)
  rintro t ⟨exit, raEq, endSP, goroutine, no, final⟩
  rw [value] at final
  refine ⟨exit, raEq, endSP, goroutine.trans thread, no, ?_⟩
  rw [final]
  have same := preserved.store 8 (tok + 80) (r 10)
  have value := has_error m tok btcdRV64ErrorITabBase (r 10) (by decide)
  exact ⟨⟨(same.read (objLive.field 72 8 (by decide))).trans value.1, value.2.1,
    (same.read (objLive.field 80 8 (by decide))).trans value.2.2⟩, same⟩

end BtcLean.Impl.ISA.RV64.Next
