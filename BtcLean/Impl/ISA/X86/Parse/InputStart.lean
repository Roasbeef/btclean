import BtcLean.Impl.ISA.RV64.Parse.InputHash
import BtcLean.Impl.ISA.X86.Parse.InputMid

/-!
  # The empty record of a new input in Core on x86-64

  Checked claims:
  * `inputStart`: the first part of a round makes an empty input at the end of
    the vector.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (InputBlank PairAt StreamAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e f : Word}
  {size n goal c d : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The stores that make an empty input. -/
theorem inputStart (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (last : readLE heap (h + 8#64) 8 = e) (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (regs : InputRegs r h n goal u) (u6 : u 6 = e) (u16 : u 16 = 0#64) (u17 : u 17 = 0#64) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 280#64, u, g, heap, fs⟩ fun t =>
      t.pc = coreAMD64ReadInputsBase + 351#64 ∧ t.fsBase = fs ∧ InputBlank e t.mem ∧
        InputMid p lib H fs kind v r a b h e size n goal heap 0 rest t.regs t.mem := by
  have ⟨host, fail, heaps, code, known, tail, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readInputs
  x_run code'
  refine leads_branch (fun no => absurd no more) fun _ => ?_
  have ⟨shownT, fixedT, valueT⟩ := tail
  x_run code' 351
  refine leads_pause (known := fun out => Changes [(e, 104), (h + 8#64, 8)] heap out ∧
    InputBlank e out ∧ readLE out (h + 8#64) 8 = e + 104#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, ⟨by x_fact; rfl, by x_fact, by x_fact, by x_fact⟩, by x_fact, env⟩
    fun out ⟨stores, blank, last1, env⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using ⟨rowTaken, taken_part headerTaken
    (by region)⟩)
  refine .done ⟨rfl, rfl, blank, env, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩, by x_fact,
    feed.since step (by simpa using ⟨offStream, by region⟩)
      (by simpa using ⟨offBytes, by region⟩),
    pair.since step (by simpa using ⟨offPair, by region⟩),
    step.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl)⟩), last1⟩

end BtcLean.Impl.ISA.X86.Parse
