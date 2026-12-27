import BtcLean.Impl.ISA.RV64.Parse.InputMid
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The empty record of a new input in Core on RV64

  Checked claims:
  * `inputStart`: the first part of a round makes an empty input at the end of
    the vector.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)}

/-- The script and the witness stack of the record at `e` are empty. -/
structure InputBlank (e : Word) (m : Memory) : Prop where
  /-- The size of the script. -/
  script : readLE m (e + 68#64) 4 = 0#64
  /-- The start of the witness items. -/
  first : readLE m (e + 80#64) 8 = 0#64
  /-- Their end. -/
  last : readLE m (e + 88#64) 8 = 0#64
  /-- The end of their block. -/
  stop : readLE m (e + 96#64) 8 = 0#64

set_option maxRecDepth 65536 in
/-- The stores that make an empty input. -/
theorem inputStart (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 4624 24) (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (last : readLE heap (h + 8#64) 8 = e) (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (count : readLE heap (r 2 - 152#64) 8 = BitVec.ofNat 64 n) (regs : InputRegs r h goal u)
    (u27 : u 27 = e) :
    Leads p lib ⟨coreRV64ReadInputsBase + 226#64, u, heap⟩ fun t =>
      t.pc = coreRV64ReadInputsBase + 294#64 ∧ InputBlank e t.mem ∧
        InputMid p lib H cell kind v r a b h e size n goal heap 0 rest t.regs t.mem := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun no => absurd no more.symm) fun _ => ?_
  rv_run code'
  rv_call (leads_clear (n := 32) bytes (dst := owned_head rowOwned (by decide)))
    with q m1 changes ⟨q10, _⟩
  have code' := code .readInputs
  rv_run code' 294
  refine leads_pause (known := fun out => Changes [(e, 104), (h + 8#64, 8)] m1 out ∧
    InputBlank e out ∧ readLE out (h + 8#64) 8 = e + 104#64 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, ⟨by rv_fact; rfl, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, env⟩
    fun out ⟨stores, blank, last1, env⟩ => ?_
  have all : Changes [(e, 104), (h + 8#64, 8), (r 2 - 4624#64, 4472)] heap out :=
    (changes_parts changes (by simpa using ⟨.inl (by region), .inr (.inr (by region))⟩)).trans
      (changes_parts stores (by simpa using ⟨.inl .refl, .inr (.inl .refl)⟩))
  have step := Since.changes (H := H) all (by simpa using ⟨rowTaken, taken_part headerTaken
    (by region), taken_part stackTaken (by region)⟩)
  have kept' := step.copy (taken_part stackTaken (b := r 2 - 152#64) (k := 8) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  refine .done ⟨rfl, blank, env, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact,
    feed.since step (by simpa using ⟨offStream, by region, by region⟩)
      (by simpa using ⟨offBytes, by region, by region⟩),
    pair.since step (by simpa using ⟨offPair, by region, by region⟩),
    step.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl),
      .inr (.inr (.inr (by region)))⟩), last1, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Parse
