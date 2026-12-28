import BtcLean.Impl.ISA.RV64.Chain.AcceptRun
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptLogs
import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.HeadersMore

/-!
  # Steps of maybeAcceptBlockHeader that keep the header chain

  Checked claims:
  * `AcceptRun.next`: calls that leave the index and the view alone keep the state
    of the function.
  * `AcceptRun.line`: a log line is a run of its own that changes a small part of the
    frame.
  * `AcceptRun.behind`: the state behind a log line.
  * `AcceptRun.scratch`: other local variables may change.
  * `AcceptRun.resave`: the function can save the node of the new block again.
  * `AcceptRun.last`: calls can treat the view as an input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S : Given} {A : Activation}
  {old : List (Word × Nat)} {u q q' : Nat → Word} {i v p a at_ : Word} {s : HeaderStore}
  {T : Hash256 → List BlockHeader} {H : Hash256} {e e' c : Nat} {m m' : Memory} {t : State}
  {out : (Nat → Word) → Memory → Prop}

/-- The state behind some calls. -/
theorem AcceptRun.next (run : AcceptRun G V P S A old u i v p a s T H e q m)
    (lib : IndexLibrary G V)
    (now : Now G S A (u 2 + 18446744073709551368#64) (G.deep + 808)
      ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room)
      ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room) [] e' m')
    (pool : Pool G S A (u 2 + 18446744073709551368#64)
      ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room)
      (s.map ++ s.marks) m')
    (bytes : ∀ r ∈ s.map ++ s.marks, Same r m m') (one : Same (i + 24#64, 24) m m')
    (two : Same (i + 56#64, 8) m m') (three : Same (v + 8#64, 24) m m')
    (free : readLE m' v 4 = 0#64) (four : Same (s.array, 8 * s.room) m m')
    (top : q' 2 = u 2 + 18446744073709551368#64) (thread : q' 27 = G.thread)
    (slots : AcceptSlots u p a m') : AcceptRun G V P S A old u i v p a s T H e' q' m' where
  now := now
  pool := pool
  fresh := List.forall_mem_cons.mpr
    ⟨(run.fresh _ (.head _)).last (now.held _ (by simp)),
      fun r mem => (run.fresh r (.tail _ mem)).last (pool.held r mem)⟩
  rest := run.rest
  top := top
  thread := thread
  slots := slots
  store := run.store.same lib one two three free (List.forall_mem_cons.mpr ⟨four, bytes⟩)

/-- A log line is a stretch of its own. -/
theorem AcceptRun.line (run : AcceptRun G V P S A old u i v p a s T H e q m) (cheap : c ≤ e) :
    Now G S ⟨u 2 + 18446744073709551368#64, logRanges (u 2 + 18446744073709551368#64), c, m⟩
      (u 2 + 18446744073709551368#64) (G.deep + 808) (logRanges (u 2 + 18446744073709551368#64))
      ((u 2 + 18446744073709551368#64, 248) :: logRanges (u 2 + 18446744073709551368#64)) [] c m :=
  run.now.inner (by region) (by region) cheap

/-- The view of the header chain and its array last. -/
theorem AcceptRun.last (run : AcceptRun G V P S A old u i v p a s T H e q m) (off : Off G (v, 32)) :
    ∀ r ∈ [(v + 8#64, 24), (s.array, 8 * s.room)], Lasting G m r :=
  List.forall_mem_cons.mpr ⟨(off.part (by region)).lasting (run.now.held (v, 32) (by simp) |>.part
    (by region)), List.forall_mem_cons.mpr ⟨(run.store.off _ (.head _)).lasting
      (run.now.held _ (by simp)), fun _ mem => (nomatch mem)⟩⟩

/-- The state behind a log line. -/
theorem AcceptRun.behind (run : AcceptRun G V P S A old u i v p a s T H e q m)
    (lib : IndexLibrary G V) (back : Reached G at_ (u 2 + 18446744073709551368#64) m
      (logRanges (u 2 + 18446744073709551368#64)) c out t) (cheap : c ≤ e) :
    AcceptRun G V P S A old u i v p a s T H (e - c) t.regs t.mem := by
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := run.rest
  obtain ⟨now, pool, spares, bytes, still⟩ := run.now.behind run.pool back (by region) (by region)
    cheap
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := run.slots
  have free := run.store.free
  delta acceptRanges at away spares
  refine run.next lib now pool bytes ?_ ?_ ?_ ?_ ?_ back.top back.thread
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | region | simp only [readMemory]

/-- The function can write the other local variables. -/
theorem AcceptRun.scratch (run : AcceptRun G V P S A old u i v p a s T H e q m)
    (lib : IndexLibrary G V) (stores : Changes [(u 2 + 18446744073709551376#64, 128),
      (u 2 + 18446744073709551528#64, 88)] m m') (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    AcceptRun G V P S A old u i v p a s T H e q' m' := by
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := run.rest
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := run.slots
  have free := run.store.free
  delta acceptRanges at away
  have wide : Changes ((u 2 + 18446744073709551368#64, 248) ::
      acceptRanges u i v s.array s.room) m m' := by region
  refine run.next lib (run.now.stores wide) (run.pool.stores run.now.able wide)
    (run.pool.same (by region) stores) ?_ ?_ ?_ ?_ ?_
    (top.trans run.top) (thread.trans run.thread) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | region | simp only [readMemory]

/-- The function can save the node of the new block again. -/
theorem AcceptRun.resave (run : AcceptRun G V P S A old u i v p a s T H e q m)
    (lib : IndexLibrary G V) (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    AcceptRun G V P S A old u i v p a s T H e q'
      (BtcLean.Impl.Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551520#64) a) := by
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃, away₄, away₅⟩ := run.rest
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := run.slots
  have free := run.store.free
  delta acceptRanges at away
  have wide : Changes ((u 2 + 18446744073709551368#64, 248) ::
      acceptRanges u i v s.array s.room) m
      (BtcLean.Impl.Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551520#64) a) := by region
  refine run.next lib (run.now.stores wide) (run.pool.stores run.now.able wide)
    (run.pool.same (w := [(u 2 + 18446744073709551520#64, 8)]) (by region) (by region)) ?_ ?_ ?_
    ?_ ?_ (top.trans run.top) (thread.trans run.thread) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | region | simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
