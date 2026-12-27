import BtcLean.Impl.ISA.RV64.Parse.InputWord

/-!
  # The script of an input in Core on RV64

  Checked claims:
  * `inputScript`: the function stores the number of the spent output and reads
    the script into the record, or the script reader has thrown.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e : Word}
  {size n goal c : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word}

/-- What the reader of the script changes in a round. -/
abbrev scriptParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e + 32#64, 4), (e + 40#64, 32), (r 2 - 4624#64, 4448)]

set_option maxRecDepth 65536 in
/-- The store and the call. -/
theorem inputScript (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (blank : InputBlank e m) (left : Room H m scriptRoom) :
    Leads p lib ⟨coreRV64ReadInputsBase + 556#64, u, m⟩ fun t =>
      (∃ xs rest', readBytes rest = some (xs, rest') ∧ rest'.length ≤ rest.length ∧
        t.pc = coreRV64ReadInputsBase + 572#64 ∧
        readLE t.mem (e + 32#64) 4 = readLE m (r 2 - 140#64) 4 ∧
        Made H scriptLayout (H.taken heap) (e + 40#64) xs t.mem ∧
        Since H [] (scriptParts r a e) (cost 1 rest rest') m t.mem ∧
        InputMid p lib H cell kind v r a b h e size n goal heap (c + cost 1 rest rest') rest'
          t.regs t.mem) ∨ (readBytes rest = none ∧ Thrown t) := by
  have ⟨env, regs, u25, feed, pair, step, last, count⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readInputs
  rv_run code'
  refine leads_pause (known := fun out => Changes [(e + 32#64, 4)] m out ∧
    readLE out (e + 32#64) 4 = readLE m (r 2 - 140#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact; exact half_back, env⟩ fun m1 ⟨stores, index, env⟩ => ?_
  have row := step.owned rowTaken
  have step1 := Since.changes (H := H) stores (by simpa using taken_part row (by region))
  have feed1 := feed.since step1 (by simpa using by region) (by simpa using by region)
  have pair1 := pair.since step1 (by simpa using by region)
  have blank1 := blank.since step1 row (by simpa using by region) (by simpa using by region)
  have empty : readLE m1 (e + 40#64 + 28#64) 4 = 0#64 := by
    rw [BitVec.add_assoc]
    exact blank1.script
  have stack1 := step1.owned (step.owned stackTaken)
  have row1 := step1.owned row
  rv_read (leads_readScript (a := a) (b := b) (o := e + 40#64) (size := size) (bs := rest)
    (env := env) (feed := feed1) (pair := by simpa only [↓readPut] using pair1)
    (site := by constructor <;> rv_side)
    (stackTaken := taken_part stack1 (by rv_side)) (taken := taken_part row1 (by rv_side))
    (empty := empty) (room := left.still step1))
    or (fun none _ thrown => .inr ⟨none, thrown⟩)
    with xs rest' q m2 found less same step2 feed2 made
  have whole : Since H [] (scriptParts r a e) (0 + cost 1 rest rest') m m2 :=
    (step1.parts (by simpa using .inr (.inl .refl))).inside step2 (by
      simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)), .inr (.inr (.inr (by region)))⟩)
  rw [Nat.zero_add] at whole
  have number := step2.copy (taken_part row1 (b := e + 32#64) (k := 4) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  refine .done (.inl ⟨xs, rest', found, less, rfl, by rv_fact, made.away fun x own => ?_, whole,
    s.next site spot stackTaken headerTaken whole ?_ env feed2 ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
        dsimp only
        rv_keeps⟩ (by rv_fact)⟩)
  · exact step1.used x (step.used x own (by simp [Outside])) (by simp [Outside])
  · simpa [Covered] using ⟨.inl .refl, .inr (.inl (by region)), .inr (.inl (by region)),
      .inr (.inr (.inl (by region)))⟩

end BtcLean.Impl.ISA.RV64.Parse
