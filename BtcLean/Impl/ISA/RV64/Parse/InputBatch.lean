import BtcLean.Impl.ISA.RV64.Parse.InputRound

/-!
  # One batch of Core's input reader on RV64

  Checked claims:
  * `inputBatch`: the loop reads all inputs of a batch, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal most all k c cap : Nat} {bs rest : List UInt8} {xs : List TxIn} {m heap : Memory}
  {r u : Nat → Word}

/-- The facts at the start of each round. The number of inputs is on the stack. -/
def InputsAt (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n bs d cap c xs k rest heap ∧
    readLE heap (r 2 - 152#64) 8 = BitVec.ofNat 64 n

/-- The batch is complete, or the decoder has refused an input. The requests so
far and the bytes that are left are `most` together. -/
def InputBatch (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, InputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreRV64ReadInputsBase + 720#64 ∧
    InputRegs r h goal t.regs) ∨ (decodeElems (α := TxIn) n bs = none ∧ Thrown t)

/-- The number of inputs between two addresses. -/
theorem input_count {i : Nat} (small : 104 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (104 * i)).sshiftRight 3 * 5675921253449092805#64 = BitVec.ofNat 64 i :=
  count_rows (k := 13) (i := 5675921253449092805) (by decide) small

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem inputBatch (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : InputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (regs : InputRegs r h goal u)
    (u27 : u 27 = d + BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 226#64, u, heap⟩
      (InputBatch p lib H cell kind v r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u heap with | _ gap ih => ?_
  obtain ⟨s, count⟩ := s
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 104 * cap < 2 ^ 63 := s.block.low
  refine (inputRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair s.first s.last s.stop (s.more (by omega) (by decide))
    count (whole.after s.since (by omega)) (s.feed.short.trans (by decide)) regs u27).bind
    fun t done => ?_
  obtain ⟨pc, q, out⟩ := t
  rcases done with ⟨x, rest', cost, one, took, spent, at_, q27, q14, mid, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ q27 q14 mid made
  subst at_
  have s' := s.next site owns rfl (by decide) (by omega) mid.env mid.step (by
    rw [mid.last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (104 * xs.length) 104).symm) mid.feed
    (made.away fun y => s.far) one took
  have count' : (xs ++ [x]).length = xs.length + 1 := by simp
  have ends : d + BitVec.ofNat 64 (104 * xs.length) + 104#64 =
      d + BitVec.ofNat 64 (104 * (xs ++ [x]).length) := by
    rw [count', BitVec.add_assoc, word_add]
    rfl
  change q 27 = d + BitVec.ofNat 64 (104 * xs.length) + 104#64 at q27
  change q 14 = (d + BitVec.ofNat 64 (104 * xs.length) + 104#64 - d).sshiftRight 3 * _ at q14
  rw [ends] at q27 q14
  rw [add_sub_cancel_word, input_count (by omega)] at q14
  have q21 := mid.regs.u21
  have code' := mid.env.code .readInputs
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun again => ?_) fun full => ?_
  · exact ih (gap - 1) (by omega) ⟨s', mid.count⟩ (by omega) (by omega) mid.regs q27 (by omega)
  · exact .done (.inl ⟨_, _, _, _, ⟨s', mid.count⟩, by omega, by omega, rfl, mid.regs⟩)

end BtcLean.Impl.ISA.RV64.Parse
