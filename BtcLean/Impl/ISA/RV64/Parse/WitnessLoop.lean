import BtcLean.Impl.ISA.RV64.Parse.InputBatch
import BtcLean.Impl.ISA.RV64.Parse.WitnessAt

/-!
  # The witness stacks of a transaction in Core on RV64

  Checked claims:
  * `witnessRound`: a round reads the witness stack of one input.
  * `witnessLoop`: the loop reads one witness stack for each input, or throws
    if the decoder of the specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d : Word}
  {size n k c all most : Nat} {bs rest rest' : List UInt8} {ins : List TxIn}
  {wits : List WitnessStack} {m start heap out : Memory} {r u : Nat → Word}

/-- One round of the loop is over. The witness stack of the current input is
read, or the decoder has refused it. -/
def WitnessDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m start : Memory) (a b d : Word) (size most : Nat) (ins : List TxIn)
    (bs : List UInt8) (wits : List WitnessStack) (k : Nat) (t : State) : Prop :=
  (∃ y rest c, WitnessAt p lib H cell kind v r m start a b d size c ins bs wits.length
      (wits ++ [y]) k rest t.mem ∧ c + 3 * rest.length ≤ most ∧
    t.pc = coreRV64ReadTxBase + 1538#64 ∧ t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧
    Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := WitnessStack) ins.length bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem witnessRound (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs wits.length wits (k + 1) rest
      heap) (paid : c + 3 * rest.length ≤ most) (u2 : u 2 = r 2 - 368#64) (u15 : u 15 = d)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 734#64, u, heap⟩
      (WitnessDone p lib H cell kind v r m start a b d size most ins bs wits k) := by
  have inside := s.inside
  have more : wits.length < ins.length := by have := s.progress.count; omega
  have ⟨_, zero1, zero2, zero3⟩ := (s.todo wits.length more le_rfl).body
  have offset := s.offset
  have stack := site.stack
  have object : Owned p.readable p.writable 8
      (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24) := by
    have row := owned_row (step := 104) s.block.owned more (by decide)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := row.aligned
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
      omega
    · exact (shown_slice (o := 80) row.toShown (by decide)).read
    · exact (owned_slice (o := 80) row (by decide)).write
  have place := site.reader owns s.block inside object
  have used : ReaderOwns H r a b (d + BitVec.ofNat 64 (104 * wits.length) + 80#64) size 4992 24
      heap := ⟨s.since.owned owns.stack, taken_part s.block.taken inside, s.since.owned owns.stream,
    s.since.owned owns.bytes, s.since.owned owns.pair⟩
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := s.env
  have room : Room H heap (3 * rest.length + 100 + scriptRoom) := whole.after s.since (by omega)
  have finish (w : Nat → Word) (w2 : w 2 = r 2 - 368#64) (w22 : w 22 = r 10)
      (w24 : w 24 = d + BitVec.ofNat 64 (104 * wits.length))
      (kept : Keeps [3, 4] w r) :
      Leads p lib ⟨coreRV64ReadTxBase + 780#64, w, heap⟩
        (WitnessDone p lib H cell kind v r m start a b d size most ins bs wits k) := by
    refine (readItems s.env place used s.frame s.feed s.pair zero1 zero2 zero3
      (room.less (by omega)) w2 w22 (by rw [w24, BitVec.add_sub_cancel]) kept).bind fun t done =>
      .done ?_
    rcases done with ⟨y, rest', one, took, env, frame, feed, pair, step, same, made, at_, t2, t22,
      kept⟩ | ⟨none, thrown⟩
    · exact .inl ⟨y, rest', _, s.next owns env one took frame feed pair step same made,
        by unfold cost; omega, at_, t2, t22, kept⟩
    · exact .inr ⟨s.progress.stuck none, thrown⟩
  have code' := code .readTx
  rv_run code' 740
  clear place used
  generalize d + BitVec.ofNat 64 (104 * wits.length) = e at *
  have code' := code .readTx
  rv_run code' 780
  exact finish _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)

/-- All witness stacks are read, or the decoder has refused one. -/
def WitnessesRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m start : Memory) (a b d : Word) (size most : Nat) (ins : List TxIn)
    (bs : List UInt8) (t : State) : Prop :=
  (∃ wits rest c, WitnessAt p lib H cell kind v r m start a b d size c ins bs ins.length wits 0
      rest t.mem ∧ c + 3 * rest.length ≤ most ∧ t.pc = coreRV64ReadTxBase + 1580#64 ∧
    t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ t.regs 14 = BitVec.ofNat 64 ins.length ∧
    t.regs 15 = d ∧ Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := WitnessStack) ins.length bs = none ∧ Thrown t)

/-- The counters for the next input. -/
theorem WitnessAt.turn {i j : Nat} (s : WitnessAt p lib H cell kind v r m start a b d size c ins
      bs i wits k rest heap) (site : TxSite p r a b size)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (env : ParseHost p lib H cell kind v out)
    (stores : Changes [(r 2 - 312#64, 16)] heap out)
    (offset : readLE out (r 2 - 312#64) 8 = BitVec.ofNat 64 (104 * j))
    (count : readLE out (r 2 - 304#64) 8 = BitVec.ofNat 64 j) :
    WitnessAt p lib H cell kind v r m start a b d size c ins bs j wits k rest out := by
  have ⟨_, frame, feed, pair, since, later, block, done, todo, progress, first, last, _, _, low,
    high⟩ := s
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have step := Since.changes (H := H) stores (by
    simpa using taken_part (since.owned owns.stack) (by region))
  have apart : Apart (d, 104 * ins.length) (r 2 - 4992#64, 4992) := block.apart owns.stack
  have avoid : ∀ q ∈ [] ++ [(r 2 - 312#64, 16)], ∀ z, Hits q z →
      Far H m d (104 * ins.length) z := by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun z hit => .inl ((taken_part owns.stack (b := r 2 - 312#64) (k := 16) (by region)).hit
      (r := (r 2 - 312#64, 16)) hit)
  have row (j : Nat) (lt : j < ins.length) : Copy heap out (d + BitVec.ofNat 64 (104 * j))
      (d + BitVec.ofNat 64 (104 * j)) 104 := by
    have part : Part (d + BitVec.ofNat 64 (104 * j), 104) (d, 104 * ins.length) :=
      part_slice (by omega)
    exact changes_copy stores (by
      simpa using ((apart.mono part).mono_right (by region)).symm)
  have first' : readLE out (r 2 - 176#64) 8 = d := by
    clear low high
    rv_fact
  have last' : readLE out (r 2 - 168#64) 8 = d + BitVec.ofNat 64 (104 * ins.length) := by
    clear low high
    rv_fact
  refine ⟨env, frame.copied (changes_copy stores (by simpa using by region)),
    feed.since step (by simpa using by region) (by simpa using by region),
    pair.since step (by simpa using by region),
    since.inside step (by simpa [Covered] using .inr (by region)),
    later.inside step (by simpa [Covered] using .inr (.inr (by region))), block.since step,
    fun j lt => ?_, fun j lt le => (todo j lt le).since step avoid (.copy (row j lt)), progress,
    first', last', offset, count, copy_keep low stores (by simpa using by region),
    copy_keep high stores (by simpa using by region)⟩
  have lt' : j < ins.length := by
    rw [List.length_zipWith] at lt
    omega
  exact (done j lt).since step avoid (.copy (row j lt'))

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem witnessTurn (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs n wits k rest heap)
    (more : n < ins.length) (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10)
    (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 1538#64, u, heap⟩ fun t =>
      t.pc = (if n + 1 < ins.length then coreRV64ReadTxBase + 734#64
        else coreRV64ReadTxBase + 1580#64) ∧
      WitnessAt p lib H cell kind v r m start a b d size c ins bs (n + 1) wits k rest t.mem ∧
      t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ t.regs 14 = BitVec.ofNat 64 ins.length ∧
      t.regs 15 = d ∧ Keeps [3, 4] t.regs r := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, rows, _, _, _⟩ := env
  have ⟨⟨shown, fixed, inverse⟩, _, _⟩ := rows.words
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have offset := s.offset
  have count := s.count
  have first := s.first
  have last := s.last
  have low := s.block.low
  have code' := code .readTx
  rv_run code'
  rw [add_sub_cancel_word, input_count (by omega)]
  simp only [word_add] at env ⊢
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(r 2 - 312#64, 16)] heap out ∧
    readLE out (r 2 - 312#64) 8 = BitVec.ofNat 64 (104 * (n + 1)) ∧
    readLE out (r 2 - 304#64) 8 = BitVec.ofNat 64 (n + 1) ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rw [Nat.mul_succ]; rv_fact, by rv_fact, env⟩
    fun m1 ⟨stores, offset, count, env⟩ => ?_
  exact .done ⟨rfl, s.turn site owns env stores offset count, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by dsimp only; rv_keeps⟩

/-- The loop over the inputs. -/
theorem witnessLoop (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs wits.length wits (k + 1) rest
      heap) (paid : c + 3 * rest.length ≤ most) (u2 : u 2 = r 2 - 368#64) (u15 : u 15 = d)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 734#64, u, heap⟩
      (WitnessesRead p lib H cell kind v r m start a b d size most ins bs) := by
  induction k generalizing wits rest c u heap with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    refine (witnessRound site owns whole enough s paid u2 u15 u22 kept).bind fun t done => ?_
    obtain ⟨pc, w, m1⟩ := t
    rcases done with ⟨y, rest', c', s', paid', at_, w2, w22, kept'⟩ | wrong
    swap
    · exact .done (.inr wrong)
    dsimp only at s' at_ w2 w22 kept'
    subst at_
    have total := s'.progress.count
    have grown : (wits ++ [y]).length = wits.length + 1 := by simp
    refine (witnessTurn site owns s' (by omega) w2 w22 kept').bind fun t done => ?_
    obtain ⟨pc, w, m2⟩ := t
    obtain ⟨at_, s2, w2, w22, w14, w15, kept2⟩ := done
    dsimp only at at_ s2 w2 w22 w14 w15 kept2
    subst at_
  · rw [ite_eq_right (by omega)]
    rw [show wits.length + 1 = ins.length by omega] at s2
    exact .done (.inl ⟨_, _, _, s2, paid', rfl, w2, w22, w14, w15, kept2⟩)
  · rw [ite_eq_left (by omega)]
    rw [← grown] at s2
    exact ih s2 paid' w2 w15 w22 kept2

end BtcLean.Impl.ISA.RV64.Parse
