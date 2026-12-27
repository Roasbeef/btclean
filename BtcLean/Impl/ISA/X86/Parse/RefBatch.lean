import BtcLean.Impl.ISA.RV64.Parse.RefReserve
import BtcLean.Impl.ISA.X86.Parse.RefRound

/-!
  # A batch of transactions on x86-64

  Checked claims:
  * `refBatch`: the loop reads transactions until the batch is complete, or the
    function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word)
open BtcLean.Impl.ISA.RV64.Parse (Room WitnessAllowed ref_count scriptRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n goal k c cap most all : Nat} {bs rest : List UInt8} {xs : List Tx} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The batch is complete, or the decoder has refused a transaction. The
requests so far and the ones for the bytes that are left are `most` together. -/
def RefBatch (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, RefsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + 3 * rest.length ≤ most ∧ WitnessAllowed (user p) (r 7) t.mem ∧
    t.pc = coreAMD64ReadTxsBase + 472#64 ∧ t.fsBase = fs ∧ RefRegs r h n goal t.regs) ∨
  (decodeElems (α := Tx) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem refBatch (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m) (whole : Room H m all)
    (enough : most + 100 + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : RefsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (allow : WitnessAllowed (user p) (r 7) heap) (paid : c + 3 * rest.length ≤ most)
    (more : xs.length < goal) (regs : RefRegs r h n goal u)
    (u3 : u 3 = d + BitVec.ofNat 64 (16 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 240#64, u, g, heap, fs⟩
      (RefBatch p lib H fs kind v l r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u g heap with
  | _ gap ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 16 * cap < 2 ^ 63 := s.block.low
  have ⟨guard, guardFixed, keep, bytes, _⟩ := s.env.host
  refine ((refRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair allow (whole.after s.since (by omega)) regs
    u3).frozen keep).bind fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, q, qf, out, seg⟩ := t
  rcases done with ⟨x, rest', one, took, at_, tls, regs, env, feed, step, last, made⟩ |
    ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ tls regs env feed step last made same
  subst at_ tls
  have s' := s.next site owns rfl rfl (by decide) (by omega) env step (by
    rw [last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (16 * xs.length) 16).symm) feed
    (made.away fun y => s.far) one took
  have allow := s.flag s' site owns allow same
  clear same
  have count : (xs ++ [x]).length = xs.length + 1 := by simp
  have first := s'.first
  have last' := s'.last
  have stop : readLE out (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := s'.stop
  obtain ⟨i, next⟩ : ∃ i, i = (xs ++ [x]).length := ⟨_, rfl⟩
  rw [← next] at last'
  change readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * i) at last'
  clear last
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have code' := code .readTxs
  x_run code'
  rw [add_sub_cancel_word, ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun again => ?_
  · refine .done (.inl ⟨_, _, _, _, s', by omega, by omega, allow, rfl, rfl,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩⟩)
  · x_run code'
    refine leads_branch (fun ends => ?_) fun _ => ?_
    · refine absurd ends ?_
      rw [next]
      exact (s'.more (by omega) (by decide)).symm
    · exact ih (gap - 1) (by omega) s' allow (by omega) (by omega) ⟨by x_fact, by x_fact,
        by x_fact, by x_fact, by x_fact, by x_fact⟩ (by rw [← next]; x_fact) (by omega)

end BtcLean.Impl.ISA.X86.Parse
