import BtcLean.Impl.ISA.X86.Parse.InputIndex

/-!
  # The sequence number of an input in Core on x86-64

  Checked claims:
  * `inputSequence`: the last part of a round reads the sequence number into the
    record and counts the inputs, or it throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells add_sub_cancel_word changes_copy copy_trans
  part_slice shown_slice taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt StreamBlock failRoom streamLimit word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e d : Word}
  {size n goal c : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}

/-- The record has all its fields. The code is in front of the test for the end
of the batch. -/
def InputCounted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e d : Word) (size n goal : Nat) (heap : Memory) (c : Nat)
    (rest : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = coreAMD64ReadInputsBase + 785#64 ∧ t.fsBase = fs ∧ 4 ≤ rest.length ∧
    (∀ y, (∀ a m, Spells a (rest.take 4) m → readLE m a 4 = y) →
      readLE t.mem (e + 72#64) 4 = y) ∧
    t.regs 6 = e + 104#64 ∧
    t.regs 0 = (e + 104#64 - d).sshiftRight 3 * 5675921253449092805#64 ∧
    t.regs 16 = 0#64 ∧ t.regs 17 = 0#64 ∧
    Since H [] [(a, 32), (e + 72#64, 4)] 0 m t.mem ∧
    InputMid p lib H fs kind v r a b h e size n goal heap c (rest.drop 4) t.regs t.mem

set_option maxRecDepth 65536 in
/-- The sequence number. -/
theorem inputSequence (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (stackTaken : H.Owned heap (r 4 - 4504#64) 4512) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H fs kind v r a b h e size n goal heap c rest u m)
    (first : readLE m h 8 = d) (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 646#64, u, g, m, fs⟩ fun t =>
      InputCounted p lib H fs kind v r a b h e d size n goal heap c rest m t ∨
      (rest.length < 4 ∧ Thrown t) := by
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
  have long : 4 ≤ rest.length := by omega
  have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 4 - 4504#64, 4512) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  have offRow : Apart (e, 104) (b + BitVec.ofNat 64 pos, 4) :=
    offBytes.mono_right (part_slice (by omega))
  x_run code'
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out) (stores : Changes [(a, 32)] m out)
      (regs : InputRegs r h n goal w) (w14 : w 14 = e + 104#64)
      (w16 : w 16 = 0#64) (w17 : w 17 = 0#64)
      (w1 : w 1 = readLE m (b + BitVec.ofNat 64 pos) 4) (first' : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 4)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 4 ∨ j = 0 ∧ rest.length = 4) :
      Leads p lib ⟨coreAMD64ReadInputsBase + 762#64, w, g, out, fs⟩ fun t =>
        InputCounted p lib H fs kind v r a b h e d size n goal heap c rest m t ∨
        (rest.length < 4 ∧ Thrown t) := by
    have ⟨w4, w13, w3, w5, w12, w15, wdf⟩ := regs
    have step2 := Since.changes (H := H) stores (by simpa using objectTaken)
    have header := step2.copy (step.owned headerTaken) (by simpa using by region)
    have lastOut : readLE out (h + 8#64) 8 = e + 104#64 := by x_fact
    have firstOut : readLE out h 8 = d := by x_fact
    have code' := env.code .readInputs
    x_run code' 785
    refine leads_pause (known := fun o => Changes [(e + 72#64, 4)] out o ∧
      readLE o (e + 72#64) 4 = readLE m (b + BitVec.ofNat 64 pos) 4 ∧ ParseHost p lib H fs kind v o)
      ⟨by region, by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
        env⟩ fun o ⟨stores', value, env⟩ => ?_
    have step3 := Since.changes (H := H) stores' (by
      simpa using taken_part (step2.owned (step.owned rowTaken)) (b := e + 72#64) (k := 4)
        (by region))
    have both : Since H [] [(a, 32), (e + 72#64, 4)] (0 + 0) m o :=
      (step2.parts (by simpa using .inl .refl)).inside step3 (by simp [Covered, Part.refl])
    have parts : Since H [] (inputParts r a e) (0 + 0) m o :=
      both.parts (by simpa using ⟨.inl .refl, .inr (.inl (by region))⟩)
    have block : Copy m o b b size := copy_trans
      (changes_copy stores' (by simpa using (offBytes.mono (part_slice (o := 72) (k := 4)
        (by decide)))))
      (changes_copy stores (by simpa using off))
    have feed2 : StreamAt (user p) H a b size (rest.drop 4) o :=
      StreamBlock.advance feed.place spells fit long block (parts.owned objectTaken)
        (parts.owned dataTaken) (by x_fact) (by x_fact) (by x_fact) place
    refine .done (.inl ⟨rfl, rfl, long, fun y all => value.trans (all _ _ (spells.take 4)),
      by x_fact, by x_fact, by x_fact, by x_fact, both, ?_⟩)
    exact mid.next site spot headerTaken parts (by simp [Covered, Part.refl]) env feed2
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
  have code' := code .readInputs
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code' 762
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 762
    refine finish (j := 0) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (.inr ⟨rfl, full⟩) <;> try x_fact
    simp [full]
  · x_run code' 762
    refine finish (j := pos + 4) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (.inl rfl) <;> try x_fact
    rw [show pos + 4 + (rest.length - 4) = pos + rest.length by omega]

end BtcLean.Impl.ISA.X86.Parse
