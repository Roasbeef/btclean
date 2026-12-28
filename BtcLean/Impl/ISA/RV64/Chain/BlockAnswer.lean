import BtcLean.Impl.ISA.RV64.Chain.BlockTaken
import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # The answers of btcd's maybeAcceptBlock

  Checked claims:
  * `HoldRun.returned`: a function on the best chain returns.
  * `HoldRun.stays`: its storage is in use at the end.
  * `BlocksAt.held`: the blocks stay the same if the function changes nothing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function returns with the registers `q` and the memory `heap`. The block `B` comes behind
the blocks `bs`. The function refuses it, or the block joins the index. An error with nothing
changed means that a block before it is not valid, or that checkBlockContext has refused it.
Then the storage is still in use. -/
def BlockAnswer (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (b i v x : Word) (s : BestStore) (t : Word) (c : CoinState)
    (W : Word → Word) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (ms : List (Word × Nat)) (k : Nat) (B : BtcLean.Block) (bs : List BtcLean.Block)
    (good : Nat → Hash256 → Bool) (last : Option Nat → Prop) (q : Nat → Word) (heap : Memory) :
    Prop :=
  LockAt heap (b + 124#64) 1#64 0xc0000000#64 0#64 ∧
    ((q 11 = ruleErrorTable ∧
        (Refuted C bs ∨ ContextAnswer C (C.after bs) B good last ruleErrorTable) ∧
        (∀ r ∈ ms ++ s.ranges, Fresh G m heap old r) ∧
        BlocksAt G V C S heap b i v s t c W f T ms k) ∨
      ∃ N s' t' c' W' f' T' ms' k', BlockTaken G V C S m old b i v x c k T B bs N s' t' c' W' f' T'
        ms' k' q heap)

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms : List (Word × Nat)} {s : BestStore} {t pc : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q u : Nat → Word}
  {out : (Nat → Word) → Memory → Prop} {o : State} {m : Memory} {g : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader}

/-- The function returns. -/
theorem HoldRun.returned (run : HoldRun G V C S H f n s t l W c depth e q o.mem)
    (at_ : o.pc = u 1) (top : o.regs 2 = u 2) (thread : o.regs 27 = u 27)
    (entry : u 2 = H.entry.base) (result : out o.regs o.mem) :
    Returned G ⟨pc, u, H.entry.mem⟩ H.entry.writes H.entry.cost out o where
  at_ := at_
  top := top
  thread := thread
  live := run.now.live
  room := by
    have := run.now.room
    dsimp only at this ⊢
    omega
  tidy := run.now.world.tidy
  kept := by
    have := run.now.kept
    dsimp only
    rwa [entry]
  out := result

/-- The storage is in use. It is the old storage or new. -/
theorem HoldRun.stays (run : HoldRun G V C S H f n s t l W c depth e q m)
    (grants : Grants G S H ms) (old : ∀ r ∈ ms, r ∈ H.old) :
    ∀ r ∈ ms ++ s.ranges, Fresh G H.entry.mem m H.old r := fun r mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact fun x hit => ⟨((grants r mem).2.1 x hit).1, ((grants r mem).2.1 x hit).2.1,
      (run.now.held r (List.mem_append_right _ (grants r mem).1) x hit).live,
      fun _ => ⟨r, old r mem, hit⟩⟩
  · exact run.fresh r mem

/-- The blocks are the same if the function changes nothing. -/
theorem BlocksAt.held (state : BlocksAt G V C S H.base H.b H.i H.v s t c W g T ms k)
    (lib : IndexLibrary G V)
    (run : HoldRun G V C S H f n s t (C.after c.chain).headers W c depth e q o.mem)
    (kept : ∀ r ∈ ms, r ∈ H.kept) : BlocksAt G V C S o.mem H.b H.i H.v s t c W g T ms k :=
  { state with
    index := run.index
    coins := run.coins
    nodes := lib.nodes_same state.nodes fun r mem => run.quiet r (kept r mem) }

end BtcLean.Impl.ISA.RV64.Chain
