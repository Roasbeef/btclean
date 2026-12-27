import BtcLean.Impl.ISA.RV64.Chain.HoldRun
import BtcLean.Impl.ISA.X86.Chain.CoinLibrary

/-!
  # The best chain while a function of a reorganization runs on x86-64

  The memory looks the same as on RV64, so the state for the memory is the one of the RV64
  files. Only the stack pointer and the goroutine are in other registers there.

  Checked claims:
  * `best_same`: unchanged memory keeps the index and the view.
  * `HoldCore.next`: the state behind some steps that leave the best chain alone.
  * `HoldCore.stores`: the function can write its own ranges.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView Now Pool same_all same_off)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The registers that the state of the RV64 files looks at. -/
def holdRegs (sp thread : Word) (j : Nat) : Word := if j = 2 then sp else thread

/-- The memory while the function is running. The words are those of the RV64 files. The
stack pointer `H.sp` is the one at the entry of a callee, so it points to the return address
of the callee. -/
abbrev HoldCore (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory) : Prop :=
  RV64.Chain.HoldRun G.base V C S H f n s t l W c depth e (holdRegs H.sp G.thread) m

/-- The place of the return address of a callee and of the arguments that it may write. -/
abbrev holdArgs (sp : Word) : Word × Nat := (sp, 64)

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f f' n n' : List (Word × Nat)} {s : BestStore} {i v t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e e' : Nat} {m m' heap : Memory}

/-- Unchanged memory keeps the index and the view. A call may have used the locks. -/
theorem best_same (h : BestIndex G.base V S m i v s t l W) (lib : IndexLibrary G V)
    (lock : LockAt heap (i + 24#64) 0#64 0#64 0#64) (two : Same (i + 56#64, 8) m heap)
    (three : Same (v + 8#64, 24) m heap) (free : readLE heap v 4 = 0#64)
    (four : ∀ r ∈ s.ranges, Same r m heap) : BestIndex G.base V S heap i v s t l W :=
  { h with
    lock := lock
    free := free
    marks := by
      rw [two.read .refl]
      exact lib.marks_same h.marks fun r mem => four r (.tail _
        (List.mem_append_right _ (List.mem_append_left _ mem)))
    status := fun x mem => ((four _ (.tail _ (List.mem_append_left _ mem))).read .refl).trans
      (h.status x mem)
    view := h.view.same three (four _ (.head _)) }

/-- The state behind steps that leave the best chain alone. -/
theorem HoldCore.next (h : HoldCore G V C S H f n s t l W c depth e m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (now : Now G.base S H.entry H.sp depth (holdRanges H.i H.v f') (holdRanges H.i H.v f' ++ H.kept)
      n' e' m')
    (pool : Pool G.base S H.entry H.sp (holdRanges H.i H.v f' ++ H.kept) s.ranges m')
    (apart : (holdRanges H.i H.v f').Pairwise Apart)
    (clear : ∀ r ∈ H.kept, Away r (holdRanges H.i H.v f')) (kept : ∀ r ∈ H.kept, Same r m m')
    (bytes : ∀ r ∈ s.ranges, Same r m m') (lock : LockAt m' (H.i + 24#64) 0#64 0#64 0#64)
    (two : Same (H.i + 56#64, 8) m m') (three : Same (H.v + 8#64, 24) m m')
    (free : readLE m' H.v 4 = 0#64) : HoldCore G V C S H f' n' s t l W c depth e' m' where
  now := now
  pool := pool
  fresh r mem := (h.fresh r mem).last (pool.held r mem)
  site := h.site
  off := h.off
  apart := apart
  clear := clear
  quiet := same_all h.quiet kept
  top := h.top
  thread := h.thread
  index := best_same h.index lib lock two three free bytes
  coins := coins.same h.coins fun r mem => bytes r (BestStore.coins_sub mem)

/-- The function can write its own ranges. -/
theorem HoldCore.stores (h : HoldCore G V C S H f n s t l W c depth e m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m') :
    HoldCore G V C S H f n s t l W c depth e m' := by
  obtain ⟨one, two, three, far⟩ := h.fixed fun r mem => ⟨r, mem, .refl⟩
  have wide : Changes (holdRanges H.i H.v f) m m' :=
    stores.mono fun _ mem => .tail _ (.tail _ (.tail _ mem))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact h.next lib coins (h.now.stores wide) (h.pool.stores h.now.able wide) h.apart h.clear
    (fun r mem => same_off stores (far r mem))
    (h.pool.same (fun r mem => ⟨r, List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem))),
      .refl⟩) stores)
    (h.index.lock.same (same_off stores one)) (same_off stores two)
    (fun x hit => same_off stores three x (part x hit))
    (((same_off stores three).read (by region)).trans h.index.free)

end BtcLean.Impl.ISA.X86.Chain
