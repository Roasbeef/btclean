import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.Stretch
import BtcLean.Impl.ISA.X86.Chain.HeadersMore

/-!
  # The state of maybeAcceptBlockHeader while it changes the header chain on x86-64

  The function owns the maps of the index and the view of the header chain.

  Checked claims:
  * `AcceptRun.next`: calls that leave the index and the view alone keep the state
    of the function.
  * `AcceptRun.line`: a log line is a run of its own that changes a small part of the
    frame.
  * `AcceptRun.behind`: the state behind a log line.
  * `AcceptRun.scratch`: other local variables may change.
  * `AcceptRun.last`: calls can treat the view as an input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain (HeaderStore HeadersAt)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given IndexView Lasting Now Off Pool)
open BtcLean.Consensus
open Wide Go

/-- The function has started with the registers `u` and the memory `m₀`. The parent
has the node `p`, and the new block has the node `a`. The rest may cost `e`. The
storage `s` is new since the start, or it is a part of `old`. -/
structure AcceptRun (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given)
    (rs : List (Word × Nat)) (cost : Nat) (m₀ : Memory) (old : List (Word × Nat)) (u : Nat → Word)
    (i v p a : Word) (s : HeaderStore) (T : Hash256 → List BlockHeader) (H : Hash256) (e : Nat)
    (q : Nat → Word) (m : Memory) : Prop where
  /-- The function was ready to start. -/
  ready : Ready G S u m₀ (acceptRanges u i v s.array s.room) [] (G.deep + 816 + 256) cost
  /-- The frame, the saved registers and the return address. -/
  mid : Midway G 248 u m₀ q m
  /-- The function is running. -/
  now : Now G.base S ⟨u 4, rs, cost, m₀⟩ (u 4 + 18446744073709551360#64) (G.deep + 816)
    ((u 4 + 18446744073709551360#64, 256) :: acceptRanges u i v s.array s.room)
    ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptRanges u i v s.array s.room) [] e m
  /-- It owns the maps of the index. -/
  pool : Pool G.base S ⟨u 4, rs, cost, m₀⟩ (u 4 + 18446744073709551360#64)
    ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptRanges u i v s.array s.room)
    (s.map ++ s.marks) m
  /-- The storage. -/
  fresh : ∀ r ∈ s.ranges, Fresh G.base m₀ m old r
  /-- The spill area. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24)
  /-- The local variables. -/
  slots : AcceptSlots u p a m
  /-- The index and the header chain. -/
  store : HeadersAt G.base V P S m i v s T H

/-- The part of the frame that a log line changes. -/
abbrev logRanges (u : Nat → Word) : List (Word × Nat) :=
  [(u 4 + 18446744073709551360#64, 56), (u 4 + 18446744073709551592#64, 16)]

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S : Given}
  {rs old : List (Word × Nat)} {u q q' : Nat → Word} {i v p a at_ fs : Word} {s : HeaderStore}
  {T : Hash256 → List BlockHeader} {H : Hash256} {cost e e' c : Nat} {m₀ m m' : Memory} {t : State}

/-- The state behind some calls. -/
theorem AcceptRun.next (run : AcceptRun G V P S rs cost m₀ old u i v p a s T H e q m)
    (lib : IndexLibrary G V) (mid : Midway G 248 u m₀ q' m')
    (now : Now G.base S ⟨u 4, rs, cost, m₀⟩ (u 4 + 18446744073709551360#64) (G.deep + 816)
      ((u 4 + 18446744073709551360#64, 256) :: acceptRanges u i v s.array s.room)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptRanges u i v s.array s.room) []
      e' m')
    (pool : Pool G.base S ⟨u 4, rs, cost, m₀⟩ (u 4 + 18446744073709551360#64)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: acceptRanges u i v s.array s.room)
      (s.map ++ s.marks) m')
    (bytes : ∀ r ∈ s.map ++ s.marks, Same r m m') (one : Same (i + 24#64, 24) m m')
    (two : Same (i + 56#64, 8) m m') (three : Same (v + 8#64, 24) m m')
    (free : readLE m' v 4 = 0#64) (four : Same (s.array, 8 * s.room) m m')
    (slots : AcceptSlots u p a m') :
    AcceptRun G V P S rs cost m₀ old u i v p a s T H e' q' m' where
  ready := run.ready
  mid := mid
  now := now
  pool := pool
  fresh := List.forall_mem_cons.mpr
    ⟨(run.fresh _ (.head _)).last (now.held _ (by simp)),
      fun r mem => (run.fresh r (.tail _ mem)).last (pool.held r mem)⟩
  spill := run.spill
  slots := slots
  store := headers_same run.store lib one two three free
    (List.forall_mem_cons.mpr ⟨four, bytes⟩)

/-- A log line is a stretch of its own. -/
theorem AcceptRun.line (run : AcceptRun G V P S rs cost m₀ old u i v p a s T H e q m)
    (cheap : c ≤ e) :
    Now G.base S ⟨u 4 + 18446744073709551360#64, logRanges u, c, m⟩
      (u 4 + 18446744073709551360#64) (G.deep + 816) (logRanges u)
      ((u 4 + 18446744073709551360#64, 256) :: (u 4, 8) :: logRanges u) [] c m :=
  run.now.inner (by region) (by region) cheap

/-- The view of the header chain and its array last, also behind writes of the
function. -/
theorem AcceptRun.last (run : AcceptRun G V P S rs cost m₀ old u i v p a s T H e q m)
    (off : Off G.base (v, 32)) (stores : Changes ((u 4 + 18446744073709551360#64, 256) ::
      acceptRanges u i v s.array s.room) m m') :
    ∀ r ∈ [(v + 8#64, 24), (s.array, 8 * s.room)], Lasting G.base m' r := by
  have now := run.now.stores stores
  exact List.forall_mem_cons.mpr ⟨(off.part (by region)).lasting
    (now.held (v, 32) (by simp) |>.part (by region)), List.forall_mem_cons.mpr
      ⟨(run.store.off _ (.head _)).lasting (now.held _ (by simp)), fun _ mem => (nomatch mem)⟩⟩

/-- The state behind a log line. -/
theorem AcceptRun.behind (run : AcceptRun G V P S rs cost m₀ old u i v p a s T H e q m)
    (lib : IndexLibrary G V)
    (back : Arrived G at_ fs (u 4 + 18446744073709551360#64) 248 u m₀ m (logRanges u) c t)
    (cheap : c ≤ e) :
    AcceptRun G V P S rs cost m₀ old u i v p a s T H (e - c) t.regs t.mem := by
  obtain ⟨now, pool, spares, bytes, still⟩ := back.behind run.now run.pool (by region) (by region)
    cheap
  have skirts := run.now.skirts
  have ready := run.ready
  have away := Ready.frame ready (n := 256) (by omega)
  have clear := ready.clear
  have apart := ready.separate
  simp only [subLiteral, List.cons_append, List.nil_append] at away
  simp only [RV64.Go.Separate, List.append_nil, and_true] at apart
  obtain ⟨c₀, c₁, c₂, c₃, c₄, -⟩ := apart
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := run.slots
  have free := run.store.free
  refine run.next lib back.mid now pool bytes ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | region | simp only [readMemory]

/-- The function can write the other local variables. -/
theorem AcceptRun.scratch (run : AcceptRun G V P S rs cost m₀ old u i v p a s T H e q m)
    (lib : IndexLibrary G V) (stores : Changes [(u 4 + 18446744073709551368#64, 128),
      (u 4 + 18446744073709551520#64, 88)] m m') (mid : Midway G 248 u m₀ q' m') :
    AcceptRun G V P S rs cost m₀ old u i v p a s T H e q' m' := by
  have ready := run.ready
  have away := Ready.frame ready (n := 256) (by omega)
  have clear := ready.clear
  have apart := ready.separate
  simp only [subLiteral, List.cons_append, List.nil_append] at away
  simp only [RV64.Go.Separate, List.append_nil, and_true] at apart
  obtain ⟨c₀, c₁, c₂, c₃, c₄, -⟩ := apart
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := run.slots
  have free := run.store.free
  have wide : Changes ((u 4 + 18446744073709551360#64, 256) ::
      acceptRanges u i v s.array s.room) m m' := by region
  refine run.next lib mid (run.now.stores wide) (run.pool.stores run.now.able wide)
    (run.pool.same (by region) stores) ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | region | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
