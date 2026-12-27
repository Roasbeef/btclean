import BtcLean.Impl.ISA.X86.Parse.InputScript
import BtcLean.Impl.ISA.X86.Parse.InputSequence

/-!
  # One round of Core's input reader on x86-64

  Checked claims:
  * `inputRound`: a round reads one input as the decoder of the specification
    does, or the function throws and the decoder refuses the input.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt bytes_takes cost failRoom inputLayout
  input_none input_some made_input scriptRoom sizeLimit)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e f d : Word}
  {size n goal : Nat} {rest : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}

/-- One input is read. The memory was `heap` before, and the vector starts at
`d`. Or the decoder has refused the input, and the function has thrown. -/
def InputDone (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e d : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest' c, Codec.decode (α := TxIn) rest = some (x, rest') ∧ rest'.length + 41 ≤ rest.length ∧
    c + rest'.length ≤ rest.length ∧ t.pc = coreAMD64ReadInputsBase + 785#64 ∧ t.fsBase = fs ∧
    t.regs 6 = e + 104#64 ∧
    t.regs 0 = (e + 104#64 - d).sshiftRight 3 * 5675921253449092805#64 ∧
    t.regs 16 = 0#64 ∧ t.regs 17 = 0#64 ∧
    InputMid p lib H fs kind v r a b h e size n goal heap c rest' t.regs t.mem ∧
    Made H inputLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := TxIn) rest = none ∧ Thrown t)

/-- One round of the loop. -/
theorem inputRound (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (stackTaken : H.Owned heap (r 4 - 4504#64) 4512) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (first : readLE heap h 8 = d) (last : readLE heap (h + 8#64) 8 = e)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (whole : Room H heap (rest.length + scriptRoom))
    (small : rest.length ≤ sizeLimit) (regs : InputRegs r h n goal u) (u6 : u 6 = e)
    (u16 : u 16 = 0#64) (u17 : u 17 = 0#64) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 280#64, u, g, heap, fs⟩
      (InputDone p lib H fs kind v r a b h e d size n goal rest heap) := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have failing : failRoom + 1 ≤ scriptRoom := by decide
  have left : Room H heap scriptRoom := whole.less (by omega)
  refine (inputStart env site spot headerTaken feed pair last stop more regs u6 u16 u17).bind
    fun t done => ?_
  obtain ⟨pc, u1, g1, m1, seg⟩ := t
  obtain ⟨at_, tls, blank, s1⟩ := done
  dsimp only at at_ tls blank s1
  subst at_ seg
  refine (inputHash site spot stackTaken headerTaken s1 blank
    ((left.still s1.step).less failing)).bind fun t done => ?_
  obtain ⟨pc, u2, g2, m2, seg⟩ := t
  rcases done with ⟨at_, tls, enough, blank, txid, _, s2⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inl (by omega)) small, thrown⟩)
  dsimp only at at_ tls blank txid s2
  subst at_ seg
  refine (inputIndex site spot stackTaken headerTaken s2
    ((left.still s2.step).less failing)).bind fun t done => ?_
  obtain ⟨pc, u3, g3, m3, seg⟩ := t
  rcases done with ⟨at_, tls, enough', index, u36, u37, step3, s3⟩ | ⟨few, thrown⟩
  swap
  · rw [List.length_drop] at few
    exact .done (.inr ⟨input_none (.inl (by omega)) small, thrown⟩)
  dsimp only at at_ tls index u36 u37 step3 s3
  subst at_ seg
  rw [List.length_drop] at enough'
  have row2 := s2.step.owned rowTaken
  have blank := blank.since step3 row2 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  refine (inputScript site spot stackTaken headerTaken s3 blank (left.still s3.step) u36 u37).bind
    fun t done => ?_
  obtain ⟨pc, u4, g4, m4, seg⟩ := t
  rw [List.drop_drop] at done
  rcases done with ⟨xs, rest', found, less, at_, tls, vout, made, step4, s4⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inr (.inl none)) small, thrown⟩)
  dsimp only at at_ tls vout made step4 s4
  subst at_ seg
  have row3 := s3.step.owned rowTaken
  have first4 : readLE m4 h 8 = d := by
    have copy := s4.step.copy (headerTaken.head 8 (by decide))
      (by simpa using ⟨by region, by region, by region, by region⟩)
    x_fact
  refine (inputSequence site spot stackTaken headerTaken s4 first4 ?_).bind fun t done => ?_
  · refine (whole.after s4.step ?_).less failing
    unfold cost
    rw [List.length_drop]
    omega
  obtain ⟨pc, u5, g5, m5, seg⟩ := t
  rcases done with ⟨at_, tls, more', sequence, u56, u50, u516, u517, step5, s5⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨input_none (.inr (.inr ⟨_, _, found, few⟩)) small, thrown⟩)
  dsimp only at at_ tls sequence u56 u50 u516 u517 step5 s5
  subst at_ seg
  obtain ⟨x, decoded, hash, script, number, order⟩ := input_some (by omega) found more'
  have took := bytes_takes found
  rw [List.length_drop] at took
  have hashLength := x.prevout.txid.length_val
  have row4 := s4.step.owned rowTaken
  have same3 := step3.copy (row2.head 32 (by decide)) (by simpa using ⟨by region, by region⟩)
  have same4 := step4.copy (row3.head 32 (by decide))
    (by simpa using ⟨by region, by region, by region⟩)
  have same5 := step5.copy (row4.head 32 (by decide)) (by simpa using ⟨by region, by region⟩)
  have index5 := step5.copy (taken_part row4 (b := e + 32#64) (k := 4) (by region))
    (by simpa using ⟨by region, by region⟩)
  have tail4 := step4.copy (taken_part row3 (b := e + 80#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have tail5 := step5.copy (taken_part row4 (b := e + 80#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region⟩)
  obtain ⟨_, zero1, zero2, zero3⟩ := blank
  have index := index _ number
  have script5 : Copy m4 m5 (e + 40#64) (e + 40#64) 32 :=
    step5.copy (taken_part row4 (b := e + 40#64) (k := 32) (by region))
      (by simpa using ⟨by region, by region⟩)
  have field : Part (e + 72#64, 4) (e, 104) := by region
  have made := made.since step5 (by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨fun y hit => feed.objectTaken.hit (r := (a, 32)) hit,
        fun y hit => rowTaken.hit (r := (_, _)) (field y hit)⟩)
    (.copy script5)
  refine .done (.inl ⟨x, rest'.drop 4, _, decoded, by rw [List.length_drop]; omega, ?_, rfl, rfl,
    u56, u50, u516, u517, s5, made_input ?_ (by x_fact) (by rwa [script]) (sequence _ (order))
      (by x_fact) (by x_fact) (by x_fact)⟩)
  · unfold cost
    simp only [List.length_drop]
    omega
  · rw [hash]
    exact ((txid.moved same3 (by simp)).moved same4 (by simp)).moved same5 (by simp)

end BtcLean.Impl.ISA.X86.Parse
