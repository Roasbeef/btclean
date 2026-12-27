import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The state in the middle of a Go function on x86-64

  Some functions are too long for one proof. The proof of a later part starts
  from the facts that `Ready` gives at the entry, from the state of the memory
  and from the registers and the saved words that `Midway` lists.

  * `xgo_resume n` starts the proof of a later part of a function with a frame
    of `n` bytes. The hypotheses are `ready`, `now` and `mid`.
    It adds that the objects that the function has allocated meet neither the
    frame nor the ranges of the caller, if `now` lists them one by one.
  * `xgo_midway` proves `Midway` at the end of the part before.

  Checked claims:
  * `Ready.other`: a new object meets neither the frame nor any range of the
    caller.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now frame_hits lastFact splitReady)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A function that started with the registers `r` and the memory `m` has a
frame of `n` bytes. It has the registers `q` and the memory `heap` now. -/
structure Midway (G : Program) (n : Nat) (r : Nat → Word) (m : Memory) (q : Nat → Word)
    (heap : Memory) : Prop where
  /-- The stack pointer. -/
  top : q 4 = r 4 - BitVec.ofNat 64 n
  /-- The frame pointer. -/
  base : q 5 = r 4 - 8#64
  /-- The goroutine. -/
  thread : q 14 = G.thread
  /-- The low half of the zero register. -/
  low : q 46 = 0#64
  /-- The high half of the zero register. -/
  high : q 47 = 0#64
  /-- The direction flag is clear. -/
  forward : Forward q
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The frame pointer of the caller. -/
  saved : readLE heap (r 4 - 8#64) 8 = r 5

/-- A new object meets neither the frame nor any range of the caller. -/
theorem Ready.other {G : Program} {S : Given} {r : Nat → Word} {m heap : Memory} {c : Word}
    {sp : Word} {rs l ws w l' news : List (Word × Nat)} {depth d n k cost cost' : Nat}
    {s : Word × Nat} (ready : Ready G S r m rs l depth cost)
    (now : Now G.base S ⟨c, ws, cost', m⟩ sp d w l' news k heap) (fit : n ≤ depth)
    (mem : s ∈ news) :
    Away s ((r 4 - BitVec.ofNat 64 n, n) :: (rs ++ (r 4, 8) :: l)) := by
  have used : ∀ t ∈ (r 4 - BitVec.ofNat 64 n, n) :: (rs ++ (r 4, 8) :: l), ∀ x, Hits t x →
      G.heap.live m x := by
    refine List.forall_mem_cons.mpr ⟨fun x hit => ?_, fun t mem x hit => ?_⟩
    · have low : G.heap.floor + depth ≤ (r 4).toNat := ready.stack.low
      have high : (r 4).toNat ≤ G.top := ready.stack.high
      obtain ⟨one, two⟩ := frame_hits (by omega) hit
      exact ready.world.stack x (by change G.heap.floor ≤ _; omega)
        (by change _ < G.top; omega)
    · rcases List.mem_append.mp mem with mem | mem
      · exact (ready.held t mem x hit).live
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (ready.linked x hit).live
        · exact (ready.shown t mem x hit).live
  intro t at_ x hit other
  obtain ⟨_, bad, _⟩ := (now.made s mem x hit).2.2.2 (used t at_ x other)
  cases bad

/-- Prove `Midway` for the current registers and the current memory. -/
macro (name := xgoMidwayTactic) "xgo_midway" : tactic => `(tactic|
  (constructor <;>
    (try simp only [↓readPut, readKnown, readMemory, subLiteral, addLiterals, BitVec.add_assoc,
      BitVec.add_zero, Forward]) <;>
    first
      | done
      | with_reducible assumption
      | with_reducible rfl
      | (x_side; done)))

/-- Start the proof of a later part of a function. -/
elab "xgo_resume " n:num : tactic => do
  let some decl ← lastFact ``Ready | throwError "no hypothesis `Ready`"
  let ready := mkIdent decl.userName
  let type := (← instantiateMVars decl.type).consumeMData
  let id := mkIdent
  let n := Syntax.mkNumLit (toString (n.getNat + 8))
  let some now ← lastFact ``Now | throwError "no hypothesis `Now`"
  let news := (← withMainContext (listItems
    (← instantiateMVars now.type).consumeMData.getAppArgs[7]!)).getD []
  evalTactic (← `(tactic|
    (have $(id `skirts) := ($(id `now)).skirts
     have $(id `away) := Ready.frame $ready (n := $n) (by omega)
     have $(id `still) := ($(id `now)).world.still
     have $(id `guard) := ($ready).guard
     have $(id `guard_in) := ($ready).guard_in
     have $(id `thread) := ($ready).thread
     have $(id `low_zero) := ($ready).zero.1
     have $(id `high_zero) := ($ready).zero.2
     have $(id `link) := ($ready).link
     have $(id `clear) := ($ready).clear
     have $(id `top) := ($ready).top
     have $(id `below) := Ready.below $ready (n := $n) (by omega) (by decide)
     have $(id `frame) := Ready.owned $ready (n := $n) (by omega) (by decide)
     have $(id `top_now) := ($(id `mid)).top
     have $(id `base_now) := ($(id `mid)).base
     have $(id `thread_now) := ($(id `mid)).thread
     have $(id `low_now) := ($(id `mid)).low
     have $(id `high_now) := ($(id `mid)).high
     have $(id `forward_now) := ($(id `mid)).forward
     have $(id `back) := ($(id `mid)).back
     have $(id `saved) := ($(id `mid)).saved
     try simp only [subLiteral] at $(id `skirts):ident
     try simp only [subLiteral, List.cons_append, List.nil_append] at $(id `away):ident
     try simp only [subLiteral] at $(id `frame):ident $(id `below):ident
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident)))
  let mut place ← `(List.Mem.head _)
  for i in [0:news.length] do
    let name := id (.mkSimple s!"other{i}")
    evalTactic (← `(tactic|
      (have $name := Ready.other $ready $(id `now) (n := $n) (by omega) $place
       try simp only [subLiteral, List.cons_append, List.nil_append] at $name:ident)))
    place ← `(List.Mem.tail _ $place)
  splitReady ready type

end BtcLean.Impl.ISA.X86.Go
