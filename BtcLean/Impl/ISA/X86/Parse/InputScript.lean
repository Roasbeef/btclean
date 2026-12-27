import BtcLean.Impl.ISA.X86.Parse.InputIndex
import BtcLean.Impl.ISA.X86.Parse.ReadScript

/-!
  # The script of an input in Core on x86-64

  Checked claims:
  * `inputScript`: the fourth part of a round reads the script into the record,
    or it throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since copy_trans taken_part)
open BtcLean.Impl.ISA.RV64.Parse (InputBlank Made Room cost readBytes scriptLayout scriptRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e : Word}
  {size n goal c : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}

/-- What the reader of the script changes in a round. -/
abbrev inputScriptParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e + 40#64, 32), (r 4 - 4504#64, 4368)]

set_option maxRecDepth 65536 in
/-- The call of the reader of the script. -/
theorem inputScript (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (stackTaken : H.Owned heap (r 4 - 4504#64) 4512) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H fs kind v r a b h e size n goal heap c rest u m)
    (blank : InputBlank e m) (left : Room H m scriptRoom) (u6 : u 6 = e + 40#64)
    (u7 : u 7 = r 7) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 641#64, u, g, m, fs⟩ fun t =>
      (∃ xs rest', readBytes rest = some (xs, rest') ∧ rest'.length ≤ rest.length ∧
        t.pc = coreAMD64ReadInputsBase + 646#64 ∧ t.fsBase = fs ∧
        readLE t.mem (e + 32#64) 4 = readLE m (e + 32#64) 4 ∧
        Made H scriptLayout (H.taken heap) (e + 40#64) xs t.mem ∧
        Since H [] (inputScriptParts r a e) (cost 1 rest rest') m t.mem ∧
        InputMid p lib H fs kind v r a b h e size n goal heap (c + cost 1 rest rest') rest'
          t.regs t.mem) ∨ (readBytes rest = none ∧ Thrown t) := by
  have mid := s
  have ⟨env, regs, u14, feed, pair, step, last⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readInputs
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 144#64, 8)] m out ∧
    readLE out (r 4 - 144#64) 8 = 2141446#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, env⟩ fun m1 ⟨stores, back, env⟩ => ?_
  have stack1 := step.owned stackTaken
  have step1 := Since.changes (H := H) stores (by
    simpa using taken_part stack1 (b := r 4 - 144#64) (k := 8) (by region))
  have feed1 := feed.since step1 (by simpa using by region) (by simpa using by region)
  have pair1 := pair.since step1 (by simpa using by region)
  have blank1 := blank.since step1 (step.owned rowTaken) (by simpa using by region)
    (by simpa using by region)
  have empty : readLE m1 (e + 40#64 + 28#64) 4 = 0#64 := by
    rw [BitVec.add_assoc]
    exact blank1.script
  have stack2 := step1.owned stack1
  have row1 := step1.owned (step.owned rowTaken)
  x_read (leads_readScript (a := a) (b := b) (o := e + 40#64) (size := size) (bs := rest)
    (w := 2141446#64) (env := env) (feed := feed1)
    (pair := by simpa only [↓readPut] using pair1) (site := by constructor <;> x_side)
    (stackTaken := taken_part stack2 (by x_side)) (taken := taken_part row1 (by x_side))
    (empty := empty) (room := left.still step1))
    or (fun none _ thrown => .inr ⟨none, thrown⟩)
    with xs rest' q m2 found less same step2 feed2 made
  have whole : Since H [] (inputScriptParts r a e) (0 + cost 1 rest rest') m m2 :=
    (step1.parts (by simpa using .inr (.inr (by region)))).inside step2 (by
      simpa [Covered] using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (by region))⟩)
  rw [Nat.zero_add] at whole
  have number := copy_trans
    (step2.copy (taken_part row1 (b := e + 32#64) (k := 4) (by region))
      (by simpa using ⟨by region, by region, by region⟩))
    (step1.copy (taken_part (step.owned rowTaken) (b := e + 32#64) (k := 4) (by region))
      (by simpa using by region))
  refine .done (.inl ⟨xs, rest', found, less, rfl, rfl, by x_fact, made.away fun x own => ?_,
    whole, mid.next site spot headerTaken whole ?_ env feed2 ⟨by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)⟩)
  · exact step1.used x (step.used x own (by simp [Outside])) (by simp [Outside])
  · simpa [Covered] using ⟨.inl .refl, .inr (.inl (by region)), .inr (.inr (by region))⟩

end BtcLean.Impl.ISA.X86.Parse
