import BtcLean.Impl.ISA.RV64.Parse.HeadVersion
import BtcLean.Impl.ISA.RV64.Parse.Held
import BtcLean.Impl.ISA.RV64.Parse.StreamRead

/-!
  # The hashes of a header in Core's block reader on RV64

  Checked claims:
  * `headPrevious`: the function copies the hash of the previous header from the
    stream to the block, or it throws.
  * `headRoot`: the same for the merkle root.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The hash of the previous header. -/
theorem headPrevious (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (left : Room H m (failRoom + 1)) (t : State)
    (s : VersionTaken p lib H cell kind v r m a b size bs t) :
    Leads p lib t (HeadStep p lib H cell kind v r m a b size bs 36 290#64) := by
  rcases s with ⟨s, at_, regs, u11, u13, u14⟩ | wrong
  swap
  · exact .done (.inr wrong)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at s at_ regs u11 u13 u14
  subst at_
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := s.feed
  unfold streamLimit at limit
  have enough := s.enough
  rw [List.length_drop] at fit slast
  rw [sfirst] at u11
  rw [slast] at u13
  rw [next] at u14
  have ⟨u2, u8, u9, u18, u19, kept⟩ := regs
  have low := s.since.owned owns.stack
  have left := left.still s.since
  have code' := code .readBlock
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun long => ?_
  · rv_fail .readBlock using code fail from low, left
    exact .inr ⟨by omega, thrown⟩
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 32) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 5264#64, 5264) (b + BitVec.ofNat 64 pos, 32) :=
    two.mono_right (part_slice (by omega))
  rv_run code'
  rv_call leads_copy (n := 32) (al := 1) (be := 1) bytes with q m1 changes ⟨_, copied⟩
  have step := Since.changes (H := H) (S := [(r 11 + 4#64, 32), (r 2 - 5264#64, 5120)])
    (heap := m1) (m := heap) (by region) (by
      simpa using ⟨taken_part (s.since.owned owns.object) (by region), taken_part low (by region)⟩)
  have object1 := step.owned objectTaken
  have text : Spells (r 11 + 4#64) ((bs.drop 4).take 32) m1 :=
    (spells.take 32).moved copied (by simp)
  have off1 : Apart (r 11 + 4#64, 32) (b, size) := by region
  have finish {w : Nat → Word} {out : Memory} {j : Nat} (env : ParseHost p lib H cell kind v out)
      (stores : Changes [(a, 32)] m1 out) (regs : HeadRegs r cell a w)
      (first : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + ((bs.drop 4).length - 32)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 32 ∨ j = 0 ∧ (bs.drop 4).length = 32) :
      Leads p lib ⟨coreRV64ReadBlockBase + 290#64, w, out⟩
        (HeadStep p lib H cell kind v r m a b size bs 36 290#64) := by
    have step1 := Since.changes (H := H) stores (by simpa using object1)
    have all : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 4, 32), (r 2 - 5264#64, 5144),
        (r 2 - 104#64, 48)] (0 + 0) heap out :=
      (step.parts (by simpa using ⟨.inr (.inl .refl), .inr (.inr (.inl (by region)))⟩)).inside step1
        (by simp [Covered, Part.refl])
    refine .done (.inl ⟨s.next site owns (n := 32) (by decide) (by omega) env all
      (StreamBlock.advance ⟨streamOwned, data, off, limit⟩ spells
        (by rw [List.length_drop]; exact fit) (by rw [List.length_drop]; omega)
        (copy_trans (step1.copy (step.owned dataTaken) (by simpa using off))
          (step.copy dataTaken (by simpa using ⟨off1, two.mono (by region)⟩)))
        (all.owned objectTaken) (all.owned dataTaken) first last' next place)
      (text.moved (n := 32)
      (step1.copy (step.owned (taken_part (s.since.owned owns.object) (by region)))
        (by simpa using by region)) (by simp)), rfl, regs⟩)
  have code' := code .readBlock
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 36 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 290
    refine finish (j := 0) env (by region) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ (by rv_fact) ?_ (by rv_fact)
      (.inr ⟨rfl, by rw [List.length_drop, full]⟩)
    rv_fact
    simp [full]
  · rv_run code' 290
    refine finish (j := pos + 32) env (by region) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ (by rv_fact) ?_ (by rv_fact) (.inl rfl)
    rv_fact
    rw [List.length_drop, show pos + 32 + (bs.length - 4 - 32) = pos + (bs.length - 4) by omega]

set_option maxRecDepth 65536 in
/-- The merkle root. -/
theorem headRoot (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (left : Room H m (failRoom + 1)) (t : State)
    (s : HeadStep p lib H cell kind v r m a b size bs 36 290#64 t) :
    Leads p lib t (HeadStep p lib H cell kind v r m a b size bs 68 312#64) := by
  rcases s with ⟨s, at_, regs⟩ | wrong
  swap
  · exact .done (.inr wrong)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at s at_ regs
  subst at_
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u2, u8, u9, u18, u19, kept⟩ := regs
  have low := s.since.owned owns.stack
  have left := left.still s.since
  have code' := code .readBlock
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadBlockBase + 312#64 ∧
    w 10 = a ∧ w 11 = r 11 + 36#64 ∧ w 12 = 32#64 ∧ HeadRegs r cell a w) ∧
    Changes [(r 2 - 88#64, 16)] heap out ∧ ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, by region, env⟩
    fun w m1 ⟨⟨w1, w10, w11, w12, regs⟩, stores, env⟩ => ?_
  have ⟨w2, w8, w9, w18, w19, kept⟩ := regs
  have step1 := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have low1 := step1.owned low
  have object1 := step1.owned (s.since.owned owns.object)
  have spare : w 2 - 4176#64 = r 2 - 4320#64 := by rw [w2]; bv_omega
  rv_read (leads_streamRead (n := 32) (d := r 11 + 36#64) (host := env.host) (fail := env.fail)
    (code := env.code)
      (feed := s.feed.since step1 (by simpa using by region) (by simpa using by region))
      (stackTaken := by rw [spare]; exact taken_part low1 (by region))
      (dstTaken := taken_part object1 (by region)) (room := left.still step1))
    or (fun none _ thrown => .inr ⟨by
      have := takeBytes_none none
      rw [List.length_drop] at this
      omega, thrown⟩)
    with xs rest q m2 found less same step2 feed2 text
  obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
  rw [spare] at step2
  have all : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 36, 32), (r 2 - 5264#64, 5144),
      (r 2 - 104#64, 48)] (0 + 0) heap m2 :=
    (step1.parts (by simpa using .inr (.inr (.inr (by region))))).inside step2.free (by
      simpa [Covered] using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (.inl (by region)))⟩)
  exact .done (.inl ⟨s.next site owns (n := 32) (by decide)
    (by rw [List.length_drop] at enough; omega) env all feed2 text, rfl,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩⟩)

end BtcLean.Impl.ISA.RV64.Parse
