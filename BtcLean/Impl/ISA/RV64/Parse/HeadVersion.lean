import BtcLean.Impl.ISA.RV64.Parse.HeadStart
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The version of a header in Core's block reader on RV64

  Checked claims:
  * `headVersion`: the function copies the first four bytes of the stream to the
    block, or it throws because the stream is too short for a header.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word}

/-- The version is in the block. The registers have the bounds of the stream and
the position of its next byte. -/
def VersionTaken (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (t : State) : Prop :=
  (HeadMid p lib H cell kind v r m a b size bs 4 t.mem ∧ t.pc = coreRV64ReadBlockBase + 250#64 ∧
    HeadRegs r cell a t.regs ∧ t.regs 11 = readLE t.mem a 8 ∧
    t.regs 13 = readLE t.mem (a + 8#64) 8 ∧ t.regs 14 = readLE t.mem (a + 24#64) 8) ∨
  (bs.length < 80 ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The version. -/
theorem headVersion (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (s : HeadMid p lib H cell kind v r m a b size bs 0 heap) (left : Room H heap (failRoom + 1))
    (regs : HeadReady r cell a heap u) :
    Leads p lib ⟨coreRV64ReadBlockBase + 118#64, u, heap⟩
      (VersionTaken p lib H cell kind v r m a b size bs) := by
  have env := s.env
  have feed := s.feed
  rw [List.drop_zero] at feed
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have ⟨u2, u11, u12, u15, u18, kept⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have low := s.since.owned owns.stack
  have code' := code .readBlock
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · rv_fail .readBlock using code fail from low, left
    exact .inr ⟨by omega, thrown⟩
  have long : 4 ≤ bs.length := by omega
  rv_run code' 144
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 5264#64, 5264) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 176
  refine leads_pause (known := fun out => Changes [(r 2 - 124#64, 4)] heap out ∧
    Copy heap out (r 2 - 124#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have text : Spells (r 2 - 124#64) (bs.take 4) m1 := (spells.take 4).copied copied (by simp)
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have code' := code .readBlock
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 194
    refine leads_pause (known := fun out => Changes [(a, 32), (r 11, 104)] m1 out ∧
      ParseHost p lib H cell kind v out) ⟨by region, env⟩ fun m2 ⟨stores2, env⟩ => ?_
    have step2 := Since.changes (H := H) stores2 (by
      simpa using ⟨step.owned objectTaken, step.owned (s.since.owned owns.object)⟩)
    have low2 := step2.owned (step.owned low)
    have left2 := (left.still step).still step2
    have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
    rv_fail .readBlock using code fail from low2, left2
    exact .inr ⟨by omega, thrown⟩
  · rv_run code' 250
    rw [toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => by omega
    refine leads_pause (known := fun out => Changes [(a, 32), (r 11, 4)] m1 out ∧
      readLE out (r 11) 4 = readLE m1 (r 2 - 124#64) 4 ∧ readLE out a 8 = b ∧
      readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (pos + 4 + (bs.length - 4)) ∧
      readLE out (a + 24#64) 8 = BitVec.ofNat 64 (pos + 4) ∧ ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact; exact half_back, by rv_fact, ?_, by rv_fact, env⟩
      fun m2 ⟨stores2, arrived, first, last, next, env⟩ => ?_
    · rv_fact
      rw [show pos + 4 + (bs.length - 4) = pos + bs.length by omega]
    have step2 := Since.changes (H := H) stores2 (by
      simpa using ⟨step.owned objectTaken, taken_part (step.owned (s.since.owned owns.object))
        (.head (by decide))⟩)
    have both : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 0, 4), (r 2 - 5264#64, 5144),
        (r 2 - 104#64, 48)] (0 + 0) heap m2 :=
      (step.parts (by simpa using .inr (.inr (.inl (by region))))).after step2
        (by simp [Covered, Part.refl])
    have same : Copy heap m2 b b size := changes_copy (rs := [(r 2 - 5264#64, 5264), (a, 32),
      (r 11, 104)]) ((changes_parts stores (by simpa using .inl (by region))).trans
        (changes_parts stores2
        (by simpa using ⟨.inr (.inl .refl), .inr (.inr (.head (by decide)))⟩)))
      (by simpa using ⟨two, off, five⟩)
    have advanced := StreamBlock.advance ⟨streamOwned, data, off, limit⟩ (heap := m2)
      (by rw [start]; exact spells) fit long same (both.owned objectTaken) (both.owned dataTaken)
      first last next (.inl rfl)
    have mid := s.next site owns (n := 4) (by decide) (by omega) env both
      (by rw [List.drop_zero]; exact advanced)
      (by
        rw [List.drop_zero, BitVec.add_zero]
        exact text.copied (copy_field (by decide) arrived) (by simp))
    refine .done (.inl ⟨mid, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by dsimp only; rv_keeps⟩, by rv_fact, ?_, by rv_fact⟩)
    rv_fact
    rw [show pos + 4 + (bs.length - 4) = pos + bs.length by omega]

end BtcLean.Impl.ISA.RV64.Parse
