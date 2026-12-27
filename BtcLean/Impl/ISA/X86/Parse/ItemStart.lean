import BtcLean.Impl.ISA.X86.Parse.ItemMid
import BtcLean.Impl.ISA.X86.Parse.ReadCompact

/-!
  # The start of one witness item in Core on x86-64

  Checked claims:
  * `itemStart`: the code appends an empty item and reads its size, or throws if
    the decoder refuses the size.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt ItemBlank Room scriptRoom failRoom streamLimit
  readSize readBytes bytes_none sizeLimit)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e f : Word}
  {size goal n : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word} {g : Flags}

/-- The size of the item is known, or the decoder has refused it. -/
def ItemSized (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size goal n : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x tail, readSize rest = some (x, tail) ∧ x.toNat ≤ sizeLimit ∧
    t.pc = coreAMD64ReadTxBase + 1386#64 ∧ t.fsBase = fs ∧
    ItemMid p lib H fs kind v r a b h e e size goal n heap 0 tail t.regs t.mem ∧
    ItemBlank e t.mem ∧ t.regs 0 = x.toBitVec) ∨
  (Codec.decode (α := CountedList UInt8) rest = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The start of a round. -/
theorem itemStart (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap)
    (stackTaken : H.Owned heap (r 4 - 4824#64) 4832) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (left : Room H heap scriptRoom) (slots : ItemSlots r h e goal n heap)
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1328#64, u, g, heap, fs⟩
      (ItemSized p lib H fs kind v r a b h e size goal n rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  have few : rest.length ≤ streamLimit := feed.short
  have ⟨_, _, targetOld⟩ := pair
  have code' := code .readTx
  x_run code'
  refine leads_branch (fun no => absurd no more) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(e, 24), (h + 8#64, 8), (r 4 - 4824#64, 4512)] heap out ∧
    ItemBlank e out ∧ readLE out (h + 8#64) 8 = e + 24#64 ∧
    readLE out (r 4 - 320#64) 8 = 2144282#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, blank, last1, back, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using ⟨rowTaken, taken_part headerTaken (by region),
      taken_part stackTaken (by region)⟩)
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region, by region⟩)
    (by simpa using ⟨offBytes, by region, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨offPair, by region, by region⟩)
  have left1 := left.still step1
  have stack1 := step1.owned stackTaken
  have ⟨pairShown, _, target⟩ := pair1
  have ⟨_, _, keep, _, _⟩ := env.host
  x_read (leads_readCompact (a := a) (b := b) (size := size) (bs := rest) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed1)
    (stackTaken := taken_part stack1 (by x_side)) (room := left1.less (by decide)))
    or (fun none _ thrown =>
      .inr ⟨bytes_none (few.trans (by decide)) (by rw [readBytes, none]; rfl), thrown⟩)
    with x tail q m2 found less same step2 feed2 ⟨q0, limit⟩
  have step2' : Since H [] [(a, 32), (r 4 - 4824#64, 4512)] 0 m1 m2 :=
    step2.free.parts (by simpa using ⟨.inl .refl, .inr (by region)⟩)
  have row1 := step1.owned rowTaken
  have same2 := step2'.copy row1 (by simpa using ⟨by region, by region⟩)
  have head2 := step2'.copy (step1.owned (taken_part headerTaken (b := h + 8#64) (k := 8)
    (by region))) (by simpa using ⟨by region, by region⟩)
  have callee : Since H [] [(a, 32), (h + 8#64, 8), (e, 24), (r 4 - 4824#64, 4512)] 0 heap m2 :=
    (step1.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl), .inr (.inr
      (.inr .refl))⟩)).inside step2'
      (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inr .refl))⟩)
  have locals := callee.copy (taken_part stackTaken (show Part (r 4 - 304#64, 48) _ by region))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  have all : Since H [] [(a, 32), (h + 8#64, 8), (e, 24), (r 4 - 4824#64, 4568)] 0 heap m2 :=
    callee.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (.inl .refl)),
      .inr (.inr (.inr (by region)))⟩)
  have ⟨b1, b2, b3⟩ := blank
  refine .done (.inl ⟨x, tail, found, limit, rfl, rfl, ⟨env, by x_fact, by x_fact, by x_fact,
    slots.copied locals, feed2, pair1.since step2' (by simpa using ⟨by region, by region⟩),
    all, by x_fact⟩, ⟨by x_fact, by x_fact, by x_fact⟩, q0⟩)

end BtcLean.Impl.ISA.X86.Parse
