import BtcLean.Impl.ISA.RV64.Parse.OutputRound

/-!
  # Reading a batch of outputs in Core on RV64

  Checked claims:
  * `outputBatch`: the loop appends decoded outputs up to the end of the batch,
    or throws if the decoder refuses one.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal k c cap most all : Nat} {bs rest : List UInt8} {xs : List TxOut} {m heap : Memory}
  {r u : Nat → Word}

/-- The facts of the output loop. An output takes at least nine bytes. -/
abbrev OutputsAt (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H cell kind v outputLayout r m a b h size 4472 4592 9 n bs d cap c xs k rest heap

/-- The batch is complete, or the decoder has refused an output. The requests so
far and the bytes that are left are `most` together. -/
def OutputBatch (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, OutputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreRV64ReadOutputsBase + 442#64 ∧
    OutputRegs r h n goal t.regs) ∨ (decodeElems (α := TxOut) n bs = none ∧ Thrown t)

/-- The number of outputs between two addresses. -/
theorem output_count {i : Nat} (small : 40 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (40 * i)).sshiftRight 3 * 14757395258967641293#64 = BitVec.ofNat 64 i :=
  count_rows (k := 5) (i := 14757395258967641293) (by decide) small

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem outputBatch (site : ReaderSite p r a b h size 4592 24)
    (owns : ReaderOwns H r a b h size 4592 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : OutputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (regs : OutputRegs r h n goal u)
    (u27 : u 27 = d + BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 184#64, u, heap⟩
      (OutputBatch p lib H cell kind v r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u heap with | _ gap ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 40 * cap < 2 ^ 63 := s.block.low
  refine (outputRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair s.last s.stop (s.more (by omega) (by decide))
    (whole.after s.since (by omega)) regs u27).bind fun t done => ?_
  obtain ⟨pc, q, out⟩ := t
  rcases done with ⟨x, rest', one, took, at_, regs, env, feed, step, last, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ regs env feed step last made
  subst at_
  have s' := s.next site owns rfl (by decide) (by omega) env step (by
    rw [last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (40 * xs.length) 40).symm) feed
    (made.away fun y => s.far) one took
  have count : (xs ++ [x]).length = xs.length + 1 := by simp
  have first := s'.first
  have last' := s'.last
  obtain ⟨g, next⟩ : ∃ g, g = (xs ++ [x]).length := ⟨_, rfl⟩
  rw [← next] at last'
  change readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * g) at last'
  clear last
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u20, u21, u22, u26, kept⟩ := regs
  have code' := code .readOutputs
  rv_run code'
  rw [add_sub_cancel_word, output_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun again => ?_) fun full => ?_
  · refine ih (gap - 1) (by omega) s' (by omega) (by omega) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rw [← next]; rv_fact) (by omega)
  · refine .done (.inl ⟨_, _, _, _, s', by omega, by omega, rfl,
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩⟩)

end BtcLean.Impl.ISA.RV64.Parse
