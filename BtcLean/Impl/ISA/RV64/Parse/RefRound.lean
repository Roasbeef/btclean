import BtcLean.Impl.ISA.RV64.Parse.ReadTx
import BtcLean.Impl.ISA.RV64.Parse.RefReserve
import BtcLean.Impl.ISA.RV64.Parse.TxTakes

/-!
  # Reading one transaction of a block in Core on RV64

  Checked claims:
  * `refRound`: one round appends the decoded transaction, or throws if the
    decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e : Word}
  {size n goal : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word}

/-- What one round of the loop has done. The new record is at `e`. -/
def RefDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 10 ≤ rest.length ∧
    t.pc = coreRV64ReadTxsBase + 198#64 ∧ RefRegs r h cell n goal t.regs ∧
    ParseHost p lib H cell kind v t.mem ∧ StreamAt p H a b size rest' t.mem ∧
    Since H [] [(a, 32), (h + 8#64, 8), (e, 16), (r 2 - 5120#64, 5000)]
      (3 * (rest.length - rest'.length)) heap t.mem ∧
    readLE t.mem (h + 8#64) 8 = e + 16#64 ∧ Made H refLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := Tx) rest = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem refRound (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 5120 24) (spot : RowSpot H r a b h size 5120 16 e heap)
    (stackTaken : H.Owned heap (r 2 - 5120#64) 5120) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (allow : WitnessAllowed p (r 10) heap)
    (left : Room H heap (3 * rest.length + 100 + scriptRoom)) (regs : RefRegs r h cell n goal u)
    (u8 : u 8 = e) :
    Leads p lib ⟨coreRV64ReadTxsBase + 176#64, u, heap⟩
      (RefDone p lib H cell kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  obtain ⟨f, ptr, given, yes⟩ := allow.flag
  have ⟨flagShown, flagFixed⟩ := given
  have code' := code .readTxs
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxsBase + 198#64 ∧
    w 2 = r 2 - 128#64 ∧ w 10 = r 10 ∧ w 11 = e ∧ RefRegs r h cell n goal w) ∧
    Changes [(e, 16), (h + 8#64, 8)] heap out ∧ readLE out (e + 8#64) 8 = 0#64 ∧
    readLE out (h + 8#64) 8 = e + 16#64 ∧ readLE out (r 10) 8 = f ∧ readLE out f 1 = 1#64 ∧
    ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, env⟩
    fun w m1 ⟨⟨w1, w2, w10, w11, regs⟩, stores, empty, last1, ptr1, yes1, env⟩ => ?_
  have step1 := Since.changes (H := H) stores
    (by simpa using ⟨rowTaken, taken_part headerTaken (by region)⟩)
  have stack1 := step1.owned stackTaken
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region⟩)
    (by simpa using ⟨offBytes, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨offPair, by region⟩)
  have allow1 : WitnessAllowed p (r 10) m1 := ⟨f, ptr1, given, yes1⟩
  have spare : w 2 - 4992#64 = r 2 - 5120#64 := by rw [w2]; bv_omega
  have site' : TxSite p w a b size := by
    constructor
    · rw [w1]; decide
    · rw [spare]; region
    · rw [w11]; exact rowOwned
    all_goals simp only [spare, w10, w11]
    · region
    · region
    · region
    · region
    · exact offStream
    · exact offBytes
    · exact offPair
    · exact eight
  have owns' : ReaderOwns H w a b (w 11) size 4992 16 m1 := by
    constructor
    · exact fun i lt => by
        have := stack1 i (by omega)
        rwa [← spare] at this
    · rw [w11]; exact step1.owned rowTaken
    · exact feed1.objectTaken
    · exact feed1.dataTaken
    · rw [w10]; exact pair1.taken
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := env.host
  have more : ∀ y, H.taken heap y → H.taken m1 y := fun y own =>
    step1.used y own (by simp [Outside])
  rv_read (leads_readTx env site' owns' feed1 (by rw [w10]; exact pair1) (by rw [w10]; exact allow1)
      (by rw [w11]; exact empty) (left.still step1))
    or (fun none _ thrown => .inr ⟨none, thrown⟩)
    with x rest' q m2 found less same step2 feed2 made
  have ⟨w2', w9, w19, w20, w21, w22, w23, w24, wk⟩ := regs
  rw [w11] at made
  rw [w11, spare] at step2
  have all := (step1.parts (T := [(a, 32), (h + 8#64, 8), (e, 16), (r 2 - 5120#64, 5000)])
    (by simp [Part.refl])).inside step2
    (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)),
    .inr (.inr (.inr (by region)))⟩)
  have last2 : readLE m2 (h + 8#64) 8 = e + 16#64 := by
    have same := step2.copy (step1.owned (taken_part headerTaken (b := h + 8#64) (k := 8)
      (by region))) (by simpa using ⟨by region, by region, by region⟩)
    rv_fact
  refine .done (.inl ⟨x, rest', found, tx_takes found, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, env,
    feed2, all.less (by unfold cost; omega), last2, made.away more⟩)

end BtcLean.Impl.ISA.RV64.Parse
