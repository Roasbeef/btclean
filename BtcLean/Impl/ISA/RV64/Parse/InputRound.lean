import BtcLean.Impl.ISA.RV64.Parse.InputLayout
import BtcLean.Impl.ISA.RV64.Parse.InputScript

/-!
  # One round of Core's input reader on RV64

  Checked claims:
  * `inputRound`: a round reads one input as the decoder of the specification
    does, or the function throws and the decoder refuses the input.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f d : Word}
  {size n goal c : Nat} {rest bs : List UInt8} {heap m : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The store of the sequence number. -/
theorem inputEnd (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (first : readLE m h 8 = d) :
    Leads p lib ⟨coreRV64ReadInputsBase + 690#64, u, m⟩ fun t =>
      t.pc = coreRV64ReadInputsBase + 716#64 ∧
        readLE t.mem (e + 72#64) 4 = readLE m (r 2 - 144#64) 4 ∧
        Since H [] [(e + 72#64, 4)] 0 m t.mem ∧ t.regs 27 = e + 104#64 ∧
        t.regs 14 = (e + 104#64 - d).sshiftRight 3 * 5675921253449092805#64 ∧
        InputMid p lib H cell kind v r a b h e size n goal heap c rest t.regs t.mem := by
  have ⟨env, regs, u25, feed, pair, step, last, count⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have code' := code .readInputs
  rv_run code' 716
  refine leads_pause (known := fun out => Changes [(e + 72#64, 4)] m out ∧
    readLE out (e + 72#64) 4 = readLE m (r 2 - 144#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact; exact half_back, env⟩ fun m1 ⟨stores, sequence, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using taken_part (step.owned rowTaken) (by region))
  exact .done ⟨rfl, sequence, step1, by rv_fact, by rv_fact, s.next site spot stackTaken headerTaken
    step1 (by simpa [Covered] using .inr (.inl (by region))) env
    (feed.since step1 (by simpa using by region) (by simpa using by region))
    ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
        dsimp only
        rv_keeps⟩ (by rv_fact)⟩

/-- One input is read. The memory was `heap` before, and the vector starts at
`d`. Or the decoder has refused the input, and the function has thrown. -/
def InputDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e d : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest' c, Codec.decode (α := TxIn) rest = some (x, rest') ∧ rest'.length + 41 ≤ rest.length ∧
    c + rest'.length ≤ rest.length ∧ t.pc = coreRV64ReadInputsBase + 716#64 ∧
    t.regs 27 = e + 104#64 ∧
    t.regs 14 = (e + 104#64 - d).sshiftRight 3 * 5675921253449092805#64 ∧
    InputMid p lib H cell kind v r a b h e size n goal heap c rest' t.regs t.mem ∧
    Made H inputLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := TxIn) rest = none ∧ Thrown t)

/-- The two parts behind the script. -/
theorem inputClose {x : List UInt8} (site : ReaderSite p r a b h size 4624 24)
    (streamTaken : H.Owned heap a 32)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (first : readLE m h 8 = d) (left : Room H m (failRoom + 1))
    (made : Made H scriptLayout (H.taken heap) (e + 40#64) x m) :
    Leads p lib ⟨coreRV64ReadInputsBase + 572#64, u, m⟩ fun t =>
      (4 ≤ rest.length ∧ t.pc = coreRV64ReadInputsBase + 716#64 ∧
        (∀ y, (∀ a m, Spells a (rest.take 4) m → readLE m a 4 = y) →
          readLE t.mem (e + 72#64) 4 = y) ∧
        Copy m t.mem e e 72 ∧ Copy m t.mem (e + 80#64) (e + 80#64) 24 ∧
        t.regs 27 = e + 104#64 ∧
        t.regs 14 = (e + 104#64 - d).sshiftRight 3 * 5675921253449092805#64 ∧
        Made H scriptLayout (H.taken heap) (e + 40#64) x t.mem ∧
        InputMid p lib H cell kind v r a b h e size n goal heap c (rest.drop 4) t.regs t.mem) ∨
      (rest.length < 4 ∧ Thrown t) := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have row := s.step.owned rowTaken
  refine (inputSequence site spot stackTaken headerTaken s left).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  rcases done with ⟨at_, enough, text, step1, s1⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at at_ text step1 s1
  subst at_
  have first1 : readLE m1 h 8 = d := by
    have copy := step1.copy (s.step.owned (headerTaken.head 8 (by decide)))
      (by simpa using ⟨by region, by region⟩)
    rv_fact
  refine (inputEnd site spot stackTaken headerTaken s1 first1).bind fun t done => ?_
  obtain ⟨pc, w2, m2⟩ := t
  obtain ⟨at_, sequence, step2, u27, u14, s2⟩ := done
  dsimp only at at_ sequence step2 u27 u14 s2
  subst at_
  have row1 := step1.owned row
  have front := copy_trans (step2.copy (row1.head 72 (by decide)) (by simpa using by region))
    (step1.copy (row.head 72 (by decide)) (by simpa using ⟨by region, by region⟩))
  have back := copy_trans
    (step2.copy (taken_part row1 (b := e + 80#64) (k := 24) (by region)) (by simpa using by region))
    (step1.copy (taken_part row (b := e + 80#64) (k := 24) (by region))
      (by simpa using ⟨by region, by region⟩))
  refine .done
    (.inl ⟨enough, rfl, fun y all => sequence.trans (all _ _ text), front, back, u27, u14,
    ?_, s2⟩)
  have locals : Part (r 2 - 144#64, 8) (r 2 - 4624#64, 4624) := by region
  have field : Part (e + 72#64, 4) (e, 104) := by region
  have script (at_ : H.Owned m (e + 40#64) 32) := step1.copy at_
    (by simpa using ⟨by region, by region⟩)
  have script2 (at_ : H.Owned m1 (e + 40#64) 32) := step2.copy at_ (by simpa using by region)
  refine (made.since step1 ?_ (.copy (script (taken_part row (by region))))).since step2 ?_
    (.copy (script2 (taken_part row1 (by region))))
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun y hit => streamTaken.hit (r := (a, 32)) hit,
      fun y hit => stackTaken.hit (r := (_, _)) (locals y hit)⟩
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun y hit => rowTaken.hit (r := (_, _)) (field y hit)

/-- One round of the loop. -/
theorem inputRound (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 4624 24) (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (first : readLE heap h 8 = d) (last : readLE heap (h + 8#64) 8 = e)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (count : readLE heap (r 2 - 152#64) 8 = BitVec.ofNat 64 n)
    (whole : Room H heap (rest.length + scriptRoom))
    (small : rest.length ≤ sizeLimit) (regs : InputRegs r h goal u) (u27 : u 27 = e) :
    Leads p lib ⟨coreRV64ReadInputsBase + 226#64, u, heap⟩
      (InputDone p lib H cell kind v r a b h e d size n goal rest heap) := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have failing : failRoom + 1 ≤ scriptRoom := by decide
  have left : Room H heap scriptRoom := whole.less (by omega)
  refine (inputStart env site spot stackTaken headerTaken feed pair last stop more count regs
    u27).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨at_, blank, s1⟩ := done
  dsimp only at at_ blank s1
  subst at_
  refine (inputHash site spot stackTaken headerTaken s1 blank
    ((left.still s1.step).less failing)).bind fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  rcases done with ⟨at_, enough, blank, txid, _, s2⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inl (by omega)) small, thrown⟩)
  dsimp only at at_ blank txid s2
  subst at_
  refine (inputIndex site spot stackTaken headerTaken s2
    ((left.still s2.step).less failing)).bind fun t done => ?_
  obtain ⟨pc, u3, m3⟩ := t
  rcases done with ⟨at_, enough', index, step3, s3⟩ | ⟨few, thrown⟩
  swap
  · rw [List.length_drop] at few
    exact .done (.inr ⟨input_none (.inl (by omega)) small, thrown⟩)
  dsimp only at at_ index step3 s3
  subst at_
  rw [List.length_drop] at enough'
  have row2 := s2.step.owned rowTaken
  have blank := blank.since step3 row2 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  refine (inputScript site spot stackTaken headerTaken s3 blank (left.still s3.step)).bind
    fun t done => ?_
  obtain ⟨pc, u4, m4⟩ := t
  rw [List.drop_drop] at done
  rcases done with ⟨xs, rest', found, less, at_, vout, made, step4, s4⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inr (.inl none)) small, thrown⟩)
  dsimp only at at_ vout made step4 s4
  subst at_
  have row3 := s3.step.owned rowTaken
  have first4 : readLE m4 h 8 = d := by
    have copy := s4.step.copy (headerTaken.head 8 (by decide))
      (by simpa using ⟨by region, by region, by region, by region⟩)
    rv_fact
  refine (inputClose site feed.objectTaken spot stackTaken headerTaken s4 first4 ?_ made).bind
    fun t done => ?_
  · refine whole.after s4.step ?_
    unfold cost
    rw [List.length_drop]
    omega
  obtain ⟨pc, u5, m5⟩ := t
  rcases done with ⟨more', at_, sequence, front, back, u27', u14, made, s5⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inr (.inr ⟨_, _, found, few⟩)) small, thrown⟩)
  dsimp only at at_ sequence front back u27' u14 made s5
  subst at_
  obtain ⟨x, decoded, hash, script, number, order⟩ := input_some (by omega) found more'
  have took := bytes_takes found
  rw [List.length_drop] at took
  have hashLength := x.prevout.txid.length_val
  have same3 := step3.copy (row2.head 32 (by decide)) (by simpa using ⟨by region, by region⟩)
  have same4 := step4.copy (row3.head 32 (by decide))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  have tail4 := step4.copy (taken_part row3 (b := e + 80#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  obtain ⟨_, zero1, zero2, zero3⟩ := blank
  have index := number _ _ index
  refine .done (.inl ⟨x, rest'.drop 4, _, decoded, by rw [List.length_drop]; omega, ?_, rfl, u27',
    u14, s5, made_input ?_ (by rv_fact) (by rwa [script]) (sequence _ order) (by rv_fact)
      (by rv_fact) (by rv_fact)⟩)
  · unfold cost
    simp only [List.length_drop]
    omega
  · rw [hash]
    exact ((txid.copied same3 (by simp)).copied same4 (by simp)).copied
      (copy_head front (k := 32) (by decide)) (by simp)

end BtcLean.Impl.ISA.RV64.Parse
