import BtcLean.Impl.ISA.RV64.Parse.FullLayout
import BtcLean.Impl.ISA.X86.Parse.ReadItems
import BtcLean.Impl.ISA.X86.Parse.TxSite

/-!
  # The loop over the witness stacks of a transaction in Core on x86-64

  Checked claims:
  * `WitnessAt.next`: one more witness stack is read, and its input record is
    finished.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice slice_apart changes_copy
  copy_slice copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (AllMade Far Made PairAt Progress RowBlock StreamAt fullLayout
  bodyLayout inputLayout made_full word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The first witness stacks are read. The inputs are in the block at `d`, and
`m` is the memory at the start of the function. The locals that the loop does
not change have their values from the memory `start`. -/
structure WitnessAt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m start : Memory) (a b d : Word) (size c : Nat) (ins : List TxIn)
    (bs : List UInt8) (i : Nat) (wits : List WitnessStack) (k : Nat) (rest : List UInt8)
    (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v heap
  /-- The saved registers. -/
  frame : ReaderFrame r v l heap
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest heap
  /-- The argument. -/
  pair : PairAt (user p) H (r 7) a heap
  /-- What has changed. -/
  since : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] c m heap
  /-- What the loop has changed. -/
  later : Since H [] [(a, 32), (d, 104 * ins.length), (r 4 - 4824#64, 4832)] c start heap
  /-- The block of the inputs. -/
  block : RowBlock H m d (104 * ins.length) heap
  /-- The inputs with their witness stacks. -/
  done : AllMade H fullLayout (Far H m d (104 * ins.length)) d
    (List.zipWith SegwitInput.mk ins wits) heap
  /-- The other inputs. -/
  todo : ∀ j (lt : j < ins.length), wits.length ≤ j →
    Made H inputLayout (Far H m d (104 * ins.length)) (d + BitVec.ofNat 64 (104 * j)) ins[j] heap
  /-- The decoder. -/
  progress : Progress 1 ins.length bs wits k rest
  /-- The spilled argument. -/
  argument : readLE heap (r 4 - 304#64) 8 = r 7
  /-- The start of the inputs. -/
  first : readLE heap (r 4 - 120#64) 8 = d
  /-- Their end. -/
  last : readLE heap (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.length)
  /-- The offset of the current input. -/
  offset : readLE heap (r 4 - 224#64) 8 = BitVec.ofNat 64 (104 * i)
  /-- The number of the current input. -/
  count : readLE heap (r 4 - 216#64) 8 = BitVec.ofNat 64 i
  /-- The first of the other locals. -/
  low : Copy start heap (r 4 - 256#64) (r 4 - 256#64) 32
  /-- The rest of the other locals. -/
  high : Copy start heap (r 4 - 208#64) (r 4 - 208#64) 144

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b d : Word}
  {size n k c i : Nat} {bs rest rest' : List UInt8} {ins : List TxIn} {wits : List WitnessStack}
  {y : WitnessStack} {m start heap out : Memory} {r : Nat → Word}

/-- The place of the next witness stack. -/
theorem WitnessAt.inside (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs i wits
      (k + 1) rest heap) :
    Part (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24) (d, 104 * ins.length) := by
  have := s.progress.count
  rw [BitVec.add_assoc, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, word_add]
  exact part_slice (by omega)

/-- One more witness stack. -/
theorem WitnessAt.next (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs i wits
      (k + 1) rest heap)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m)
    (env : ParseHost p lib H fs kind v out)
    (one : Codec.decode rest = some (y, rest')) (took : rest'.length + 1 ≤ rest.length)
    (frame : ReaderFrame r v l out) (feed : StreamAt (user p) H a b size rest' out)
    (pair : PairAt (user p) H (r 7) a out)
    (step : Since H [] [(a, 32), (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24),
      (r 4 - 4824#64, 4832)] n heap out)
    (same : Copy heap out (r 4 - 256#64) (r 4 - 256#64) 192)
    (argument : readLE out (r 4 - 304#64) 8 = r 7)
    (made : Made H stackLayout (H.taken heap)
      (d + BitVec.ofNat 64 (104 * wits.length) + 80#64) y.val out) :
    WitnessAt p lib H fs kind v l r m start a b d size (c + n) ins bs i (wits ++ [y]) k rest'
      out := by
  have inside := s.inside
  have ⟨_, _, _, _, since, later, block, done, todo, progress, _, first, last, offset, count, low,
    high⟩ := s
  have total := progress.count
  have new : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] (c + n) m out :=
    since.trans step (by simp) (by
      simpa using ⟨.inl (.inl .refl), .inr fun x hit => block.fresh x (inside x hit),
        .inl (.inr .refl)⟩)
  have wide : Covered [(a, 32), (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24),
      (r 4 - 4824#64, 4832)] [(a, 32), (d, 104 * ins.length), (r 4 - 4824#64, 4832)] := by
    simpa [Covered] using ⟨.inl .refl, .inr (.inl inside), .inr (.inr .refl)⟩
  have more : wits.length < ins.length := by omega
  have avoid : ∀ q ∈ [] ++ [(a, 32), (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24),
      (r 4 - 4824#64, 4832)], ∀ z, Hits q z → Far H m d (104 * ins.length) z := by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun z hit => .inl (owns.stream.hit (r := (a, 32)) hit), fun z hit => .inr (inside z hit),
      fun z hit => .inl (owns.stack.hit (r := (r 4 - 4824#64, 4832)) hit)⟩
  have row (j n : Nat) (fit : 104 * j + n ≤ 104 * ins.length)
      (gap : Apart (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24)
        (d + BitVec.ofNat 64 (104 * j), n)) :
      Copy heap out (d + BitVec.ofNat 64 (104 * j)) (d + BitVec.ofNat 64 (104 * j)) n := by
    have part : Part (d + BitVec.ofNat 64 (104 * j), n) (d, 104 * ins.length) := part_slice fit
    refine step.copy (taken_part block.taken part) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨((block.apart owns.stream).mono part).symm, gap,
      ((block.apart owns.stack).mono part).symm⟩
  have place : d + BitVec.ofNat 64 (104 * wits.length) + 80#64 =
      d + BitVec.ofNat 64 (104 * wits.length + 80) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have low' := block.low
  have other (j : Nat) (lt : j < ins.length) (ne : j ≠ wits.length) :
      Apart (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24)
        (d + BitVec.ofNat 64 (104 * j), 104) := by
    rw [place]
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact slice_apart (by omega) (by omega)
    · exact (slice_apart (by omega) (by omega)).symm
  have counted : (wits ++ [y]).length = wits.length + 1 := by simp
  have first' : readLE out (r 4 - 120#64) 8 = d := by
    clear low high
    have part := copy_slice (o := 136) (k := 8) same (by omega)
    rw [show r 4 - 256#64 + BitVec.ofNat 64 136 = r 4 - 120#64 by bv_omega] at part
    x_fact
  have last' : readLE out (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.length) := by
    clear low high
    have part := copy_slice (o := 144) (k := 8) same (by omega)
    rw [show r 4 - 256#64 + BitVec.ofNat 64 144 = r 4 - 112#64 by bv_omega] at part
    x_fact
  have offset' : readLE out (r 4 - 224#64) 8 = BitVec.ofNat 64 (104 * i) := by
    clear low high
    have part := copy_slice (o := 32) (k := 8) same (by omega)
    rw [show r 4 - 256#64 + BitVec.ofNat 64 32 = r 4 - 224#64 by bv_omega] at part
    x_fact
  have count' : readLE out (r 4 - 216#64) 8 = BitVec.ofNat 64 i := by
    clear low high
    have part := copy_slice (o := 40) (k := 8) same (by omega)
    rw [show r 4 - 256#64 + BitVec.ofNat 64 40 = r 4 - 216#64 by bv_omega] at part
    x_fact
  have low'' : Copy heap out (r 4 - 256#64) (r 4 - 256#64) 32 := fun i lt => same i (by omega)
  have high'' : Copy heap out (r 4 - 208#64) (r 4 - 208#64) 144 := by
    have part := copy_slice (o := 48) (k := 144) same (by omega)
    rwa [show r 4 - 256#64 + BitVec.ofNat 64 48 = r 4 - 208#64 by bv_omega] at part
  refine ⟨env, frame, feed, pair, new, later.inside step wide, block.since step, fun j lt => ?_,
    fun j lt le => ?_, progress.step one took, argument, first', last', offset', count',
    copy_trans low'' low, copy_trans high'' high⟩
  · have lt' : j < ins.length ∧ j < (wits ++ [y]).length := by
      rw [List.length_zipWith] at lt
      omega
    rw [List.getElem_zipWith]
    change Made H fullLayout _ (d + BitVec.ofNat 64 (104 * j)) _ _
    rcases Nat.lt_or_eq_of_le (show j ≤ wits.length by omega) with less | eq
    · have old := done j (by rw [List.length_zipWith]; omega)
      rw [List.getElem_zipWith] at old
      rw [List.getElem_append_left less]
      exact old.since step avoid (.copy (row j 104 (by omega) (other j lt'.1 (by omega))))
    · subst eq
      have := (todo wits.length more le_rfl).body.1.since step avoid
        fun q lt own => row wits.length 80 (by omega) ?_ q (by
          simp only [bodyLayout] at own
          omega)
      · simp only [List.getElem_concat_length]
        exact made_full this (made.away fun z own => own.elim
          (fun own => since.used z own (by simp [Outside])) fun hit =>
            block.taken.hit (r := (d, 104 * ins.length)) hit)
      · rw [place]
        exact slice_apart (by omega) (by omega)
  · refine (todo j lt (by omega)).since step avoid (.copy (row j 104 (by omega) ?_))
    exact other j lt (by omega)

end BtcLean.Impl.ISA.X86.Parse
