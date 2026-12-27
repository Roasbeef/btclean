import BtcLean.Impl.ISA.X86.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.InputStart

/-!
  # The hash of an input in Core on x86-64

  Checked claims:
  * `inputHash`: the second part of a round copies the 32 bytes of the hash from
    the stream, or it throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells add_sub_cancel_word changes_copy copy_append
  copy_trans part_slice shown_slice)
open BtcLean.Impl.ISA.RV64.Parse (InputBlank Room StreamAt StreamBlock copy_field failRoom
  streamLimit word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e : Word}
  {size n goal c : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The copy of the hash. -/
theorem inputHash (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (stackTaken : H.Owned heap (r 4 - 4504#64) 4512) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H fs kind v r a b h e size n goal heap c rest u m)
    (blank : InputBlank e m) (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 351#64, u, g, m, fs⟩ fun t =>
      (t.pc = coreAMD64ReadInputsBase + 515#64 ∧ t.fsBase = fs ∧ 32 ≤ rest.length ∧
        InputBlank e t.mem ∧ Spells e (rest.take 32) t.mem ∧ Since H [] (inputParts r a e) 0 m t.mem
        ∧
        InputMid p lib H fs kind v r a b h e size n goal heap c (rest.drop 32) t.regs t.mem) ∨
      (rest.length < 32 ∧ Thrown t) := by
  have mid := s
  have ⟨env, regs, u14, feed, pair, step, last⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (a, 32) at streamOwned
  change Shown (reads p) 1 (b, size) at data
  change Shown (reads p) 8 (r 7, 16) at pairShown
  unfold streamLimit at limit
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have stack1 := step.owned stackTaken
  have code' := code .readInputs
  x_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  x_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · x_fail .readInputs using code fail from stack1, (left.less (by decide))
    exact .inr ⟨by omega, thrown⟩
  have long : 32 ≤ rest.length := by omega
  have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, 32) := shown_slice data (by omega)
  have offSrc : Apart (r 4 - 4504#64, 4512) (b + BitVec.ofNat 64 pos, 32) :=
    two.mono_right (part_slice (by omega))
  have offRow : Apart (e, 104) (b + BitVec.ofNat 64 pos, 32) :=
    offBytes.mono_right (part_slice (by omega))
  x_run code'
  refine leads_pause (known := fun out => Changes [(e, 32)] m out ∧
    readLE out e 8 = readLE m (b + BitVec.ofNat 64 pos) 8 ∧
    readLE out (e + 8#64) 8 = readLE m (b + BitVec.ofNat 64 pos + 8#64) 8 ∧
    readLE out (e + 16#64) 8 = readLE m (b + BitVec.ofNat 64 pos + 16#64) 8 ∧
    readLE out (e + 24#64) 8 = readLE m (b + BitVec.ofNat 64 pos + 24#64) 8 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, f0, f1, f2, f3, env⟩ => ?_
  have copied : Copy m m1 e (b + BitVec.ofNat 64 pos) (8 + 8 + 8 + 8) :=
    copy_append (copy_append (copy_append (copy_field (by decide) f0)
      (copy_field (by decide) f1)) (copy_field (by decide) f2)) (copy_field (by decide) f3)
  have step1 := Since.changes (H := H) stores (by
    simpa using (step.owned rowTaken).head 32 (by decide))
  have feed1 := feed.since step1 (by simpa using by region) (by simpa using by region)
  have blank1 := blank.since step1 (step.owned rowTaken) (by simpa using by region)
    (by simpa using by region)
  have text : Spells e (rest.take 32) m1 := (spells.take 32).moved copied (by simp [long])
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out) (stores : Changes [(a, 32)] m1 out)
      (regs : InputRegs r h n goal w) (w14 : w 14 = e + 104#64) (first : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 32)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 32 ∨ j = 0 ∧ rest.length = 32) :
      Leads p lib ⟨coreAMD64ReadInputsBase + 515#64, w, g, out, fs⟩ fun t =>
        (t.pc = coreAMD64ReadInputsBase + 515#64 ∧ t.fsBase = fs ∧ 32 ≤ rest.length ∧
          InputBlank e t.mem ∧ Spells e (rest.take 32) t.mem ∧
          Since H [] (inputParts r a e) 0 m t.mem ∧
          InputMid p lib H fs kind v r a b h e size n goal heap c (rest.drop 32) t.regs t.mem) ∨
        (rest.length < 32 ∧ Thrown t) := by
    have step2 := Since.changes (H := H) stores (by simpa using step1.owned objectTaken)
    have both : Since H [] (inputParts r a e) (0 + 0) m out := (step1.parts (by
      simpa using .inr (.inl (by region)))).inside step2 (by simp [Covered, Part.refl])
    have block : Copy m out b b size := copy_trans
      (changes_copy stores (by simpa using off))
      (step1.copy dataTaken (by simpa using by region))
    have feed2 : StreamAt (user p) H a b size (rest.drop 32) out :=
      StreamBlock.advance feed.place spells fit long block (step2.owned (step1.owned objectTaken))
        (step2.owned (step1.owned dataTaken)) first last' next place
    exact .done (.inl ⟨rfl, rfl, long,
      blank1.since step2 (step1.owned (step.owned rowTaken)) (by simpa using by region)
        (by simpa using by region),
      text.moved (n := 32) (step2.copy (step1.owned (step.owned (rowTaken.head 32 (by decide))))
        (by simpa using by region)) (by simp [long]), both,
      mid.next site spot headerTaken both (by simp [Covered, Part.refl]) env feed2 regs w14⟩)
  have code' := env.code .readInputs
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 32 := by
      have := congrArg BitVec.toNat same
      rw [add_sub_cancel_word, toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code' 515
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 515
    refine finish (j := 0) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;>
      try x_fact
    simp [full]
  · x_run code' 515
    refine finish (j := pos + 32) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (.inl rfl) <;>
      try x_fact
    rw [show pos + 32 + (rest.length - 32) = pos + rest.length by omega]

end BtcLean.Impl.ISA.X86.Parse
