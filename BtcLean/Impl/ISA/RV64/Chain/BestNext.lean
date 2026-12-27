import BtcLean.Impl.ISA.RV64.Chain.BestRun
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectLogs
import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary

/-!
  # Steps of connectBestChain that keep the best chain

  Checked claims:
  * `BestRun.next`: calls that leave the storage alone keep the state of the function.
  * `BestRun.call`: a call that only uses the locks is such a step.
  * `BestRun.line`: a log line is a run of its own that changes a small part of the
    frame.
  * `BestRun.behind`: the state behind a log line.
  * `BestRun.scratch`: other local variables may change.
  * `BestRun.last`: calls can treat the view as an input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {A : Activation}
  {old : List (Word × Nat)} {u q q' : Nat → Word} {i v t at_ : Word} {s : BestStore}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState}
  {depth e e' k : Nat} {m m' : Memory} {x : State}
  {rs : List (Word × Nat)} {pc : Word} {post : State → Prop}
  {out : (Nat → Word) → Memory → Prop}

/-- The state behind some calls. -/
theorem BestRun.next (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (now : Now G S A (u 2 + 18446744073709551328#64) depth
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v)
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) [] e' m')
    (pool : Pool G S A (u 2 + 18446744073709551328#64)
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) s.ranges m')
    (bytes : ∀ r ∈ s.ranges, Same r m m')
    (lock : LockAt m' (i + 24#64) 0#64 0#64 0#64)
    (two : Same (i + 56#64, 8) m m') (three : Same (v + 8#64, 24) m m')
    (free : readLE m' v 4 = 0#64) (top : q' 2 = u 2 + 18446744073709551328#64)
    (thread : q' 27 = G.thread) (slots : BestSlots S u m') :
    BestRun G V C S A old u i v s t l W c depth e' q' m' where
  now := now
  pool := pool
  fresh := fun r mem => (run.fresh r mem).last (pool.held r mem)
  rest := run.rest
  top := top
  thread := thread
  slots := slots
  index := run.index.same lib lock two three free bytes
  coins := coins.same run.coins fun r mem => bytes r (.tail _
    (List.mem_append_right _ (List.mem_append_right _ mem)))

/-- A log line is a stretch of its own. -/
theorem BestRun.line (run : BestRun G V C S A old u i v s t l W c depth e q m) (cheap : k ≤ e) :
    Now G S ⟨u 2 + 18446744073709551328#64, sideRanges (u 2 + 18446744073709551328#64), k, m⟩
      (u 2 + 18446744073709551328#64) depth (sideRanges (u 2 + 18446744073709551328#64))
      ((u 2 + 18446744073709551328#64, 288) ::
        (u 2 + 18446744073709551328#64 + 296#64, 24) ::
          sideRanges (u 2 + 18446744073709551328#64)) [] k m :=
  run.now.inner (by region) (by region) cheap

/-- The view of the best chain and its array last. -/
theorem BestRun.last (run : BestRun G V C S A old u i v s t l W c depth e q m) :
    ∀ r ∈ [(v + 8#64, 24), (s.array, 8 * s.room)], Lasting G m r :=
  List.forall_mem_cons.mpr ⟨(run.rest.off.part (by region)).lasting
    (run.now.held (v, 32) (by simp) |>.part (by region)), List.forall_mem_cons.mpr
      ⟨(run.index.off _ (.head _)).lasting (run.pool.held _ (.head _)),
        fun _ mem => (nomatch mem)⟩⟩

/-- The state behind a log line. -/
theorem BestRun.behind (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (back : Reached G at_ (u 2 + 18446744073709551328#64) m
      (sideRanges (u 2 + 18446744073709551328#64)) k out x) (cheap : k ≤ e) :
    BestRun G V C S A old u i v s t l W c depth (e - k) x.regs x.mem := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨now, pool, spares, bytes, still⟩ := run.now.behind run.pool back (by region) (by region)
    cheap
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := run.slots
  have free := run.index.free
  have lock := run.index.lock
  delta bestRanges at away spares
  refine run.next lib coins now pool bytes ?_ ?_ ?_ ?_ back.top back.thread
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lock.same (by region)
  all_goals first | region | simp only [readMemory]

/-- The function can write the other local variables. -/
theorem BestRun.scratch (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (stores : Changes [(u 2 + 18446744073709551336#64, 48),
      (u 2 + 18446744073709551392#64, 128), (u 2 + 18446744073709551528#64, 88)] m m')
    (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    BestRun G V C S A old u i v s t l W c depth e q' m' := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := run.slots
  have free := run.index.free
  have lock := run.index.lock
  delta bestRanges at away
  have wide : Changes ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) m m' := by region
  refine run.next lib coins (run.now.stores wide) (run.pool.stores run.now.able wide)
    (run.pool.same (by region) stores) ?_ ?_ ?_ ?_
    (top.trans run.top) (thread.trans run.thread) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lock.same (by region)
  all_goals first | region | simp only [readMemory]

/-- A call that only uses the locks keeps the best chain and the local variables. -/
theorem BestRun.call (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k out))
    (sub : Covered rs [(u 2 + 18446744073709551336#64, 48), (i + 24#64, 24), (v, 4)])
    (locks : ∀ q heap, Spares [(i + 24#64, 24), (v, 4)] rs m heap → out q heap →
      LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ readLE heap v 4 = 0#64) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap → BestRun G V C S A old u i v s t l W c depth (e - k) q' heap →
      Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := run.slots
  have wide : Covered [(u 2 + 18446744073709551336#64, 48), (i + 24#64, 24), (v, 4)]
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) := by region
  have sub' : Covered rs ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) :=
    fun r mem => by
      obtain ⟨r', one, part⟩ := sub r mem
      obtain ⟨r'', two, part'⟩ := wide r' one
      exact ⟨r'', two, part.trans part'⟩
  refine leads_keep run.now run.pool call (fun _ _ => rfl) run.top run.thread sub' sub'
    (fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' heap top thread _ now still spares ⟨pool, bytes, result⟩ frozen => ?_
  have spares' : Spares ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v)
      [(u 2 + 18446744073709551336#64, 48), (i + 24#64, 24), (v, 4)] m heap :=
    fun r mem x hit away => spares r mem x hit (outside_iff.mpr fun r' one other => by
      obtain ⟨r'', two, part⟩ := sub r' one
      exact outside_iff.mp away r'' two (part x other))
  delta bestRanges at away spares'
  obtain ⟨lock, free⟩ := locks q' heap (fun r mem x hit away => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact spares _ (by simp) x hit away
    · obtain rfl := List.mem_singleton.mp mem
      exact spares (v, 32) (by simp) x ((show Part (v, 4) (v, 32) by region) x hit) away) result
  refine next q' heap result (run.next lib coins now pool bytes lock ?_ ?_ free top thread
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) ?_ frozen
  all_goals first | region | simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
