import BtcLean.Impl.ISA.RV64.Parse.ItemMid
import BtcLean.Impl.ISA.RV64.Parse.ReadScript

/-!
  # The size of a witness item in Core on RV64

  Checked claims:
  * `itemStart`: a round of the loop over the items appends an empty item and
    reads the size of its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f : Word}
  {size : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word}

/-- A new item is a header of zeros. -/
structure ItemBlank (e : Word) (m : Memory) : Prop where
  /-- The start. -/
  first : readLE m e 8 = 0#64
  /-- The end. -/
  last : readLE m (e + 8#64) 8 = 0#64
  /-- The end of the block. -/
  stop : readLE m (e + 16#64) 8 = 0#64

/-- The size of the item is known, or the decoder has refused it. -/
def ItemSized (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x tail, readSize rest = some (x, tail) ∧ x.toNat ≤ sizeLimit ∧
    t.pc = coreRV64ReadTxBase + 932#64 ∧
    ItemMid p lib H cell kind v r a b h e size heap 0 tail t.regs t.mem ∧ ItemBlank e t.mem ∧
    t.regs 10 = x.toBitVec ∧ t.regs 21 = e) ∨
  (Codec.decode (α := CountedList UInt8) rest = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The start of a round. -/
theorem itemStart (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 4992 24) (spot : RowSpot H r a b h size 4992 24 e heap)
    (stackTaken : H.Owned heap (r 2 - 4992#64) 4992) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (left : Room H heap scriptRoom) (regs : ItemRegs r h u) (u21 : u 21 = e) :
    Leads p lib ⟨coreRV64ReadTxBase + 896#64, u, heap⟩
      (ItemSized p lib H cell kind v r a b h e size rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have few : rest.length ≤ streamLimit := feed.short
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun no => absurd no more) fun _ => ?_
  rv_run code' 928
  refine leads_pause (known := fun out => Changes [(e, 24), (h + 8#64, 8)] heap out ∧
    ItemBlank e out ∧ readLE out (h + 8#64) 8 = e + 24#64 ∧
    ParseHost p lib H cell kind v out)
    ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, env⟩
    fun m1 ⟨stores, blank, last1, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using ⟨rowTaken, taken_part headerTaken (by region)⟩)
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region⟩)
    (by simpa using ⟨offBytes, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨offPair, by region⟩)
  have left1 := left.still step1
  have stack1 := step1.owned stackTaken
  have ⟨pairShown, _, target⟩ := pair1
  have code' := env.code .readTx
  rv_run code'
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := rest) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed1)
    (stackTaken := taken_part stack1 (by rv_side))
    (room := left1.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown =>
      .inr ⟨bytes_none (few.trans (by decide)) (by rw [readBytes, none]; rfl), thrown⟩)
    with x tail q m2 found less same step2 feed2 ⟨q10, limit⟩
  have step2' : Since H [] [(a, 32), (r 2 - 4992#64, 4624)] 0 m1 m2 :=
    step2.free.parts (by simpa using ⟨.inl .refl, .inr (by region)⟩)
  have row1 := step1.owned rowTaken
  have same2 := step2'.copy row1 (by simpa using ⟨by region, by region⟩)
  have head2 := step2'.copy (step1.owned (taken_part headerTaken (b := h + 8#64) (k := 8)
    (by region))) (by simpa using ⟨by region, by region⟩)
  have ⟨b1, b2, b3⟩ := blank
  refine .done (.inl ⟨x, tail, found, limit, rfl, ⟨env, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact, feed2,
    pair1.since step2' (by simpa using ⟨by region, by region⟩),
    (step1.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl)⟩)).inside step2'
      (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inr .refl))⟩), by rv_fact⟩,
    ⟨by rv_fact, by rv_fact, by rv_fact⟩, q10, by rv_fact⟩)

end BtcLean.Impl.ISA.RV64.Parse
