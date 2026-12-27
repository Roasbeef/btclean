import BtcLean.Impl.ISA.X86.Parse.InputRound

/-!
  # A batch of inputs in Core on x86-64

  Checked claims:
  * `inputBatch`: after the loop the vector holds the inputs of the batch, or
    the function throws and the decoder refuses the list.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word count_rows)
open BtcLean.Impl.ISA.RV64.Parse (Room cost inputLayout scriptRoom word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n goal k c cap most all : Nat} {bs rest : List UInt8} {xs : List TxIn} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The facts of the input loop. An input takes at least 41 bytes. -/
abbrev InputsAt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H fs kind v l inputLayout r m a b h size 4440 4504 4512 41 n bs d cap c xs k rest
    heap

/-- The batch is complete, or the decoder has refused an input. The requests so
far and the bytes that are left are `most` together. -/
def InputBatch (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, InputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreAMD64ReadInputsBase + 794#64 ∧
    t.fsBase = fs ∧ InputRegs r h n goal t.regs ∧ t.regs 16 = 0#64 ∧ t.regs 17 = 0#64) ∨
  (decodeElems (α := TxIn) n bs = none ∧ Thrown t)

/-- The number of inputs between two addresses. -/
theorem input_count {i : Nat} (small : 104 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (104 * i)).sshiftRight 3 * 5675921253449092805#64 = BitVec.ofNat 64 i :=
  count_rows (k := 13) (i := 5675921253449092805) (by decide) small

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem inputBatch (site : ReaderSite p r l a b h size 4504 4512 24)
    (owns : ReaderOwns H r a b h size 4504 4512 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : InputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (regs : InputRegs r h n goal u)
    (u6 : u 6 = d + BitVec.ofNat 64 (104 * xs.length)) (u16 : u 16 = 0#64) (u17 : u 17 = 0#64) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 280#64, u, g, heap, fs⟩
      (InputBatch p lib H fs kind v l r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u g heap with
  | _ gap ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 104 * cap < 2 ^ 63 := s.block.low
  refine (inputRound s.env site (s.spot owns (by omega) (by decide)) (s.since.owned owns.stack)
    (s.since.owned owns.object) s.feed s.pair s.first s.last s.stop (s.more (by omega) (by decide))
    (whole.after s.since (by omega)) (s.feed.short.trans (by decide)) regs u6 u16 u17).bind
    fun t done => ?_
  obtain ⟨pc, q, qf, out, seg⟩ := t
  rcases done with ⟨x, rest', cost, one, took, spent, at_, tls, q6, q0, q16, q17, mid, made⟩ |
    ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ tls q6 q0 q16 q17 mid made
  subst at_ seg
  have s' := s.next site owns rfl rfl (by decide) (by omega) mid.env mid.step (by
    rw [mid.last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (104 * xs.length) 104).symm) mid.feed
    (made.away fun y => s.far) one took
  have count' : (xs ++ [x]).length = xs.length + 1 := by simp
  have ends : d + BitVec.ofNat 64 (104 * xs.length) + 104#64 =
      d + BitVec.ofNat 64 (104 * (xs ++ [x]).length) := by
    rw [count', BitVec.add_assoc, word_add]
    rfl
  change q 6 = d + BitVec.ofNat 64 (104 * xs.length) + 104#64 at q6
  change q 0 = (d + BitVec.ofNat 64 (104 * xs.length) + 104#64 - d).sshiftRight 3 * _ at q0
  rw [ends] at q6 q0
  rw [add_sub_cancel_word, input_count (by omega)] at q0
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := mid.regs
  have code' := mid.env.code .readInputs
  x_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun again => ?_) fun full => ?_
  · exact ih (gap - 1) (by omega) s' (by omega) (by omega)
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact) (by x_fact) (by omega)
  · exact .done (.inl ⟨_, _, _, _, s', by omega, by omega, rfl, rfl,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩,
      by x_fact, by x_fact⟩)

end BtcLean.Impl.ISA.X86.Parse
