import BtcLean.Impl.ISA.RV64.Parse.RefRound

/-!
  # One batch of Core's reader of a block's transactions on RV64

  Checked claims:
  * `refBatch`: the loop reads all transactions of a batch, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal k c cap most all : Nat} {bs rest : List UInt8} {xs : List Tx} {m heap : Memory}
  {r u : Nat → Word}

/-- The batch is complete, or the decoder has refused a transaction. The
requests so far and the ones for the bytes that are left are `most` together. -/
def RefBatch (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, RefsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + 3 * rest.length ≤ most ∧ t.pc = coreRV64ReadTxsBase + 320#64 ∧
    RefRegs r h cell n goal t.regs) ∨ (decodeElems (α := Tx) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem refBatch (site : ReaderSite p r a b h size 5120 24)
    (owns : ReaderOwns H r a b h size 5120 24 m) (whole : Room H m all)
    (enough : most + 100 + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : RefsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (allow : WitnessAllowed p (r 10) heap)
    (paid : c + 3 * rest.length ≤ most) (more : xs.length < goal)
    (regs : RefRegs r h cell n goal u) (u8 : u 8 = d + BitVec.ofNat 64 (16 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxsBase + 176#64, u, heap⟩
      (RefBatch p lib H cell kind v r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u heap with | _ gap ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 16 * cap < 2 ^ 63 := s.block.low
  refine ((refRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair allow (whole.after s.since (by omega)) regs
    u8).frozen s.env.host.keep).bind fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, q, out⟩ := t
  rcases done with ⟨x, rest', one, took, at_, regs, env, feed, step, last, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ regs env feed step last made same
  subst at_
  have s' := s.next site owns rfl (by decide) (by omega) env step (by
    rw [last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (16 * xs.length) 16).symm) feed
    (made.away fun y => s.far) one took
  have allow := s.flag s' site owns allow same
  clear same
  have count : (xs ++ [x]).length = xs.length + 1 := by simp
  have first := s'.first
  have last' := s'.last
  have stop : readLE out (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := s'.stop
  obtain ⟨g, next⟩ : ∃ g, g = (xs ++ [x]).length := ⟨_, rfl⟩
  rw [← next] at last'
  change readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * g) at last'
  clear last
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .readTxs
  rv_run code'
  rw [add_sub_cancel_word, ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun again => ?_
  · refine .done (.inl ⟨_, _, _, _, s', by omega, by omega, rfl,
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by dsimp only; rv_keeps⟩⟩)
  · rv_run code' 176
    refine leads_branch (fun ends => ?_) fun _ => ?_
    · refine absurd ends.symm ?_
      rw [next]
      exact s'.more (by omega) (by decide)
    · refine ih (gap - 1) (by omega) s' allow (by omega) (by omega) ⟨by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
        (by rw [← next]; rv_fact) (by omega)

end BtcLean.Impl.ISA.RV64.Parse
