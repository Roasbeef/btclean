import BtcLean.Impl.ISA.RV64.Parse.OutputScript

/-!
  # The amount of an output in Core on RV64

  Checked claims:
  * `outputTail`: a round of the loop moves the stream behind the amount and
    reads the rest.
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
/-- A round moves the stream behind the bytes of the amount, which are on the
stack. The memory was `heap` at the start of the round. -/
theorem outputTail (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b h size 4592 24) (spot : RowSpot H r a b h size 4592 40 e heap)
    (stackTaken : H.Owned heap (r 2 - 4592#64) 4592) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest m) (pair : PairAt p H (r 10) a m)
    (step : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 2 - 4592#64, 4472)] 0 heap m)
    (text : Spells (r 2 - 144#64) (rest.take 8) m) (enough : 8 ≤ rest.length)
    (empty : readLE m (e + 36#64) 4 = 0#64) (last : readLE m (h + 8#64) 8 = e + 40#64)
    (left : Room H m scriptRoom) (regs : OutputRegs r h n goal u) (u27 : u 27 = e + 40#64)
    (u10 : u 10 = readLE m (a + 8#64) 8 - readLE m a 8) (u11 : u 11 = readLE m a 8)
    (u12 : u 12 = readLE m (a + 24#64) 8 + 8#64) (u13 : u 13 = a)
    (u16 : u 16 = readLE m (a + 8#64) 8) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 396#64, u, m⟩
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
  rw [sfirst] at u11
  rw [slast, sfirst, add_sub_cancel_word] at u10
  rw [slast] at u16
  rw [next, word_add] at u12
  have code' := code .readOutputs
  rv_run code'
  have own : ∀ q ∈ [(a, 32)], H.Owned m q.1 q.2 := by simpa using objectTaken
  have finish {w : Nat → Word} {out : Memory} {j : Nat} (env : ParseHost p lib H cell kind v out)
      (stores : Changes [(a, 32)] m out) (u27 : w 27 = e + 40#64)
      (regs : OutputRegs r h n goal w) (first : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 8)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 8 ∨ j = 0 ∧ rest.length = 8) :
      Leads p lib ⟨coreRV64ReadOutputsBase + 402#64, w, out⟩
        (OutputDone p lib H cell kind v r a b h e size n goal rest heap) := by
    have step1 := Since.changes (H := H) stores own
    have block : Copy m out b b size := changes_copy stores (by simpa using off)
    refine outputScript env site spot stackTaken headerTaken
      (StreamBlock.advance ⟨streamOwned, data, off, limit⟩ spells fit enough block
        (step1.owned objectTaken) (step1.owned dataTaken) first last' next place)
      (pair.since step1 (by simpa using eight)) (step.inside step1 (by simp [Covered, Part.refl]))
      (text.moved (n := 8) (changes_copy stores (by simpa using by region)) (by simp)) enough
      (by unfold sizeLimit; omega) (by rv_fact) (by rv_fact) (left.still step1) regs u27
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 8 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 402
    refine finish (j := 0) ‹_› ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
      (.inr ⟨rfl, full⟩) <;> try rv_fact
    simp [full]
  · rv_run code' 402
    refine finish (j := pos + 8) ‹_› ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
      (.inl rfl) <;> try rv_fact
    rw [show pos + 8 + (rest.length - 8) = pos + rest.length by omega]

end BtcLean.Impl.ISA.RV64.Parse
