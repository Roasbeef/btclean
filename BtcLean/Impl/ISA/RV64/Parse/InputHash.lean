import BtcLean.Impl.ISA.RV64.Parse.FailLibrary
import BtcLean.Impl.ISA.RV64.Parse.InputStart
import BtcLean.Impl.ISA.RV64.Parse.ReadScript

/-!
  # The hash of an input in Core on RV64

  Checked claims:
  * `inputHash`: the second part of a round copies the 32 bytes of the hash from
    the stream, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)}

/-- The empty fields survive changes elsewhere. -/
theorem InputBlank.since (blank : InputBlank e m) (step : Since H [] S d m out)
    (taken : H.Owned m e 104) (one : ∀ q ∈ S, Apart q (e + 68#64, 4))
    (two : ∀ q ∈ S, Apart q (e + 80#64, 24)) : InputBlank e out := by
  obtain ⟨script, first, last, stop⟩ := blank
  have left := step.copy (taken_part taken (part_slice (o := 68) (k := 4) (by decide))) one
  have right := step.copy (taken_part taken (part_slice (o := 80) (k := 24) (by decide))) two
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The copy of the hash. -/
theorem inputHash (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (blank : InputBlank e m) (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 294#64, u, m⟩ fun t =>
      (t.pc = coreRV64ReadInputsBase + 438#64 ∧ 32 ≤ rest.length ∧ InputBlank e t.mem ∧
        Spells e (rest.take 32) t.mem ∧ Since H [] (inputParts r a e) 0 m t.mem ∧
        InputMid p lib H cell kind v r a b h e size n goal heap c (rest.drop 32) t.regs t.mem) ∨
      (rest.length < 32 ∧ Thrown t) := by
  have ⟨env, regs, u25, feed, pair, step, last, count⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have stack1 := step.owned stackTaken
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · rv_fail .readInputs using code fail from stack1, left
    exact .inr ⟨by omega, thrown⟩
  rv_run code'
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 32) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 4624#64, 4624) (b + BitVec.ofNat 64 pos, 32) :=
    two.mono_right (part_slice (by omega))
  have offRow : Apart (e, 104) (b + BitVec.ofNat 64 pos, 32) :=
    offBytes.mono_right (part_slice (by omega))
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc offRow ⊢
  rv_call (leads_copy (n := 32) bytes (src := src) (dst := owned_head rowOwned (by decide)))
    with q1 m1 changes ⟨q10, copied⟩
  have step1 := Since.changes (H := H) changes (by simpa using
    ⟨(step.owned rowTaken).head 32 (by decide), taken_part stack1 (by region)⟩)
  have feed1 := feed.since step1 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have blank1 := blank.since step1 (step.owned rowTaken) (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have text : Spells e (rest.take 32) m1 := (spells.take 32).copied copied (by simp)
  have long : 32 ≤ rest.length := by omega
  have finish {w : Nat → Word} {out : Memory} {j : Nat} (env : ParseHost p lib H cell kind v out)
      (stores : Changes [(a, 32)] m1 out) (regs : InputRegs r h goal w) (w25 : w 25 = e + 104#64)
      (first : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 32)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 32 ∨ j = 0 ∧ rest.length = 32) (t : State)
      (is : t = ⟨coreRV64ReadInputsBase + 438#64, w, out⟩) :
      t.pc = coreRV64ReadInputsBase + 438#64 ∧ 32 ≤ rest.length ∧ InputBlank e t.mem ∧
        Spells e (rest.take 32) t.mem ∧ Since H [] (inputParts r a e) 0 m t.mem ∧
        InputMid p lib H cell kind v r a b h e size n goal heap c (rest.drop 32) t.regs t.mem := by
    subst is
    have step2 := Since.changes (H := H) stores (by simpa using step1.owned objectTaken)
    have both : Since H [] (inputParts r a e) (0 + 0) m out := (step1.parts (by
      simpa using ⟨.inr (.inl (by region)), .inr (.inr (.inl (by region)))⟩)).after step2
      (by simp [Covered, Part.refl])
    have feed2 : StreamAt p H a b size (rest.drop 32) out :=
      StreamBlock.advance ⟨streamOwned, data, off, limit⟩ (by rw [start]; exact spells) fit long
        (both.copy dataTaken (by simpa using ⟨off, offBytes, by region, by region⟩))
        (both.owned objectTaken) (both.owned dataTaken) first last next place
    exact ⟨rfl, long,
      blank1.since step2 (step1.owned (step.owned rowTaken)) (by simpa using by region)
      (by simpa using by region), text.copied (n := 32) (step2.copy (step1.owned (step.owned
        (rowTaken.head 32 (by decide)))) (by simpa using by region)) (by simp), both,
      s.next site spot stackTaken headerTaken both (by simp [Covered, Part.refl]) env feed2 regs
        w25⟩
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 32 := by
      have := congrArg BitVec.toNat same
      rw [add_sub_cancel_word, toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 438
    refine .done (.inl (finish (j := 0) env ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
      (.inr ⟨rfl, full⟩) _ rfl)) <;> try rv_fact
    simp [full]
  · rv_run code' 438
    refine .done (.inl (finish (j := pos + 32) env ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
      (.inl rfl) _ rfl)) <;> try rv_fact
    rw [show pos + 32 + (rest.length - 32) = pos + rest.length by omega]

end BtcLean.Impl.ISA.RV64.Parse
