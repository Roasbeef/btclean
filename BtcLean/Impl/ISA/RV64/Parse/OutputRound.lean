import BtcLean.Impl.ISA.RV64.Parse.OutputTail

/-!
  # Reading one output in Core on RV64

  Checked claims:
  * `outputRound`: one round appends the decoded output, or throws if the
    decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal k c cap : Nat} {bs rest : List UInt8} {xs : List TxOut} {m heap : Memory}
  {r u : Nat → Word}

variable {e f : Word}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem outputRound (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 4592 24) (spot : RowSpot H r a b h size 4592 40 e heap)
    (stackTaken : H.Owned heap (r 2 - 4592#64) 4592) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (last : readLE heap (h + 8#64) 8 = e) (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (left : Room H heap scriptRoom) (regs : OutputRegs r h n goal u) (u27 : u 27 = e) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 184#64, u, heap⟩
      (OutputDone p lib H cell kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u20, u21, u22, u26, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readOutputs
  rv_run code'
  refine leads_branch (fun no => absurd no more) fun _ => ?_
  rv_run code' 228
  refine leads_pause (known := fun out => Changes [(e, 40), (h + 8#64, 8)] heap out ∧
    readLE out (e + 36#64) 4 = 0#64 ∧ readLE out (h + 8#64) 8 = e + 40#64 ∧
    ParseHost p lib H cell kind v out) ⟨by region, by rv_fact; rfl, by rv_fact, env⟩
    fun m1 ⟨stores, empty, last1, env⟩ => ?_
  have own : ∀ q ∈ [(e, 40), (h + 8#64, 8)], H.Owned heap q.1 q.2 := by
    simpa using ⟨rowTaken, taken_part headerTaken (by region)⟩
  have step1 := Since.changes (H := H) stores own
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region⟩)
    (by simpa using ⟨offBytes, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨offPair, by region⟩)
  have left1 := left.still step1
  have stack1 := step1.owned stackTaken
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have code' := code .readOutputs
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · rv_fail .readOutputs using code fail from stack1, (left1.less (by decide))
    exact .inr ⟨output_short (by omega), thrown⟩
  rv_run code' 332
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 8) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 4592#64, 4592) (b + BitVec.ofNat 64 pos, 8) :=
    two.mono_right (part_slice (by omega))
  have offRow : Apart (e, 40) (b + BitVec.ofNat 64 pos, 8) :=
    offBytes.mono_right (part_slice (by omega))
  have offHead : Apart (h, 24) (b + BitVec.ofNat 64 pos, 8) :=
    six.mono_right (part_slice (by omega))
  generalize place : b + BitVec.ofNat 64 pos = q at spells src offSrc offRow offHead ⊢
  rv_run code' 396
  refine leads_pause (known := fun out => Changes [(r 2 - 144#64, 8)] m1 out ∧
    Copy m1 out (r 2 - 144#64) q 8 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m2 ⟨stores2, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step2 := Since.changes (H := H) stores2 (by simpa using taken_part stack1 (by region))
  have both : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 2 - 4592#64, 4472)] (0 + 0) heap m2 :=
    (step1.parts (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl)⟩)).inside step2
      (by simpa [Covered] using .inr (.inr (.inr (by region))))
  have text : Spells (r 2 - 144#64) (rest.take 8) m2 := (spells.take 8).moved (n := 8)
    (copy_trans copied (changes_copy stores (by simpa using ⟨offRow, by region⟩))) (by simp)
  refine outputTail env site spot stackTaken headerTaken
    (feed1.since step2 (by simpa using by region) (by simpa using by region))
    (pair1.since step2 (by simpa using by region)) both text (by omega) (by rv_fact) (by rv_fact)
    (left1.still step2) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    try rv_fact
  · rw [add_sub_cancel_word]
  · rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Parse
