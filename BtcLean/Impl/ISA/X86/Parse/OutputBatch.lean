import BtcLean.Impl.ISA.RV64.Parse.OutputBatch
import BtcLean.Impl.ISA.X86.Parse.OutputRound

/-!
  # A batch of outputs in Core on x86-64

  The reader takes the outputs in batches, for which it reserves the memory
  first. The loop reads outputs until the batch is complete.

  Checked claims:
  * `outputBatch`: after the loop the vector holds the outputs of the batch, or
    the function throws and the decoder refuses the list.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word)
open BtcLean.Impl.ISA.RV64.Parse (Room outputLayout output_count scriptRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n goal k c cap most all : Nat} {bs rest : List UInt8} {xs : List TxOut} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The facts of the output loop. An output takes at least nine bytes. -/
abbrev OutputsAt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H fs kind v l outputLayout r m a b h size 4408 4472 4480 9 n bs d cap c xs k rest
    heap

/-- The batch is complete, or the decoder has refused an output. The requests so
far and the bytes that are left are `most` together. -/
def OutputBatch (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, OutputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreAMD64ReadOutputsBase + 434#64 ∧
    t.fsBase = fs ∧ OutputRegs r h n goal t.regs) ∨
  (decodeElems (α := TxOut) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem outputBatch (site : ReaderSite p r l a b h size 4472 4480 24)
    (owns : ReaderOwns H r a b h size 4472 4480 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : OutputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (regs : OutputRegs r h n goal u)
    (u6 : u 6 = d + BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 208#64, u, g, heap, fs⟩
      (OutputBatch p lib H fs kind v l r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u g heap with
  | _ gap ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 40 * cap < 2 ^ 63 := s.block.low
  refine (outputRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair s.last s.stop (s.more (by omega) (by decide))
    (whole.after s.since (by omega)) regs u6).bind fun t done => ?_
  obtain ⟨pc, q, qf, out, seg⟩ := t
  rcases done with
    ⟨x, rest', one, took, at_, tls, regs, env, feed, step, last, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ tls regs env feed step last made
  subst at_ tls
  have s' := s.next site owns rfl rfl (by decide) (by omega) env step (by
    rw [last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (40 * xs.length) 40).symm) feed
    (made.away fun y => s.far) one took
  have count : (xs ++ [x]).length = xs.length + 1 := by simp
  have first := s'.first
  have last' := s'.last
  obtain ⟨i, next⟩ : ∃ i, i = (xs ++ [x]).length := ⟨_, rfl⟩
  rw [← next] at last'
  change readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * i) at last'
  clear last
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have code' := code .readOutputs
  x_run code'
  rw [add_sub_cancel_word, output_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun again => ?_) fun full => ?_
  · refine ih (gap - 1) (by omega) s' (by omega) (by omega) ⟨by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact⟩ (by rw [← next]; x_fact) (by omega)
  · refine .done (.inl ⟨_, _, _, _, s', by omega, by omega, rfl, rfl,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩⟩)

end BtcLean.Impl.ISA.X86.Parse
