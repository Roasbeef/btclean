import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.X86.Chain.HoldRun

/-!
  # A part of a function that does not touch the best chain on x86-64

  A log line is a part of a function. It allocates its arguments, and it only writes
  some local variables. A theorem about such a part does not need to know the best chain.

  Checked claims:
  * `line_done`: the end of such a part.
  * `HoldRun.stretch`: the function goes on behind such a part.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation CoinState CoinView Given IndexView Now)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

/-- The run has reached the address `at_`. The next callee has its return address at `sp`.
Since the memory `m` the run has written only the ranges `rs` at or above `sp`. -/
structure LineDone (G : Program) (at_ fs sp : Word) (m : Memory) (rs : List (Word × Nat))
    (cost : Nat) (t : State) : Prop where
  /-- The next instruction. -/
  at_ : t.pc = at_
  /-- The thread base is the same. -/
  tls : t.fsBase = fs
  /-- The fixed registers. -/
  regs : HoldRegs G (sp + 8#64) t.regs
  /-- Bytes in use stay in use. -/
  live : ∀ x, G.heap.live m x → G.heap.live t.mem x
  /-- The heap has shrunk by at most the cost. -/
  room : G.heap.room m ≤ G.heap.room t.mem + cost
  /-- The records are in order. -/
  tidy : G.tidy t.mem
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, G.heap.Safe sp m x → Outside rs x → t.mem x = m x

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n w new rs ls : List (Word × Nat)} {s : BestStore} {t pc at_ sp fs : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e k cost : Nat}
  {q : Nat → Word} {g : Flags} {m m' : Memory} {post : State → Prop} {x : State}

/-- The end of the part. -/
theorem line_done (now : Now G.base S ⟨sp, rs, cost, m⟩ sp depth w ls new k m')
    (regs : HoldRegs G (sp + 8#64) q) :
    Leads G.p G.lib ⟨at_, q, g, m', fs⟩ (LineDone G at_ fs sp m rs cost) := by
  refine .done ⟨rfl, rfl, regs, now.live, ?_, now.world.tidy, now.kept⟩
  have one : G.heap.room m + k ≤ G.heap.room m' + cost := now.room
  dsimp only
  omega

/-- The state behind a part that writes the ranges `rs`. -/
theorem HoldRun.behind (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (back : LineDone G at_ fs H.sp m rs k x) (sub : Covered rs f) (cheap : k ≤ e) :
    HoldRun G V C S H f n s t l W c depth (e - k) x.regs x.mem ∧ Spares f rs m x.mem := by
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have wide' : Covered rs (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := wide r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  obtain ⟨one, two, three, far⟩ := run.fixed sub
  obtain ⟨now, pool, spares, bytes, -⟩ := run.now.behind (G := G.base) (out := fun _ _ => True)
    (at_ := at_) (t := ⟨at_, fun k => if k = 1 then at_ else if k = 2 then H.sp else G.thread,
      x.mem⟩) run.pool ⟨rfl, rfl, rfl, back.live, back.room, back.tidy, back.kept, trivial⟩ wide
        wide' cheap
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m x.mem := fun y hit => spares r mem y hit
    (outside_iff.mpr fun u one other => away u one y hit other)
  have third : Same (H.v, 32) m x.mem :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact ⟨⟨HoldCore.next run.toHoldRun lib coins now pool run.apart run.clear
    (fun r mem => same (List.mem_append_right _ mem) (far r mem)) bytes
    (run.index.lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
    (fun y hit => third y (part y hit)) ((third.read (by region)).trans run.index.free), run.high,
      back.regs⟩,
    fun r mem y hit off => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) y hit
      off⟩

/-- The function goes on behind a part that writes the ranges `rs`. -/
theorem HoldRun.stretch (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (sub : Covered rs f)
    (use : Covered ls f) (cheap : k ≤ e)
    (part : Now G.base S ⟨H.sp, rs, k, m⟩ H.sp depth rs ls [] k m →
      Leads G.p G.lib ⟨pc, q, g, m, fs⟩ (LineDone G at_ fs H.sp m rs k))
    (next : ∀ q g heap, True → HoldRun G V C S H f n s t l W c depth (e - k) q heap →
      Spares f rs m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, q, g, m, fs⟩ post := by
  have own {rs : List (Word × Nat)} (sub : Covered rs f) :
      Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have use' : Covered ls (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := own use r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  refine ((part (run.now.inner (own sub) use' cheap)).frozen G.keep).bind
    fun ⟨pc', q', g', heap, fs'⟩ ⟨back, frozen⟩ => ?_
  obtain ⟨run, spares⟩ := run.behind lib coins back sub cheap
  obtain rfl : pc' = at_ := back.at_
  obtain rfl : fs' = fs := back.tls
  exact next q' g' heap trivial run spares frozen

end BtcLean.Impl.ISA.X86.Chain
