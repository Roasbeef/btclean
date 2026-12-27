import BtcLean.Impl.ISA.X86.Parse.InputBatch
import BtcLean.Impl.ISA.X86.Parse.WitnessAt

/-!
  # The witness stacks of a transaction in Core on x86-64

  Checked claims:
  * `witnessRound`: a round reads the witness stack of one input.
  * `witnessLoop`: the loop reads one witness stack for each input, or throws
    if the decoder of the specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part changes_copy changes_parts copy_slice
  copy_trans add_sub_cancel_word ofNat_zero part_slice shown_slice owned_slice)
open BtcLean.Impl.ISA.RV64.Parse (Far Made Room StreamAt PairAt owned_row
  scriptRoom streamLimit cost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b d : Word}
  {size n k c all most : Nat} {bs rest : List UInt8} {ins : List TxIn}
  {wits : List WitnessStack} {m start heap out : Memory} {r u : Nat → Word} {g : Flags}

/-- The locals on the stack may change while the state of the loop holds. The
loop counters get the new input number `j`. -/
theorem WitnessAt.stored {i j : Nat} (s : WitnessAt p lib H fs kind v l r m start a b d size c ins
      bs i wits k rest heap) (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m) (env : ParseHost p lib H fs kind v out)
    {qs : List (Word × Nat)} (stores : Changes qs heap out)
    (inside : ∀ q ∈ qs, Part q (r 4 - 312#64, 248))
    (spared : ∀ q ∈ qs, Apart q (r 4 - 304#64, 8) ∧ Apart q (r 4 - 256#64, 32) ∧
      Apart q (r 4 - 208#64, 144))
    (offset : readLE out (r 4 - 224#64) 8 = BitVec.ofNat 64 (104 * j))
    (count : readLE out (r 4 - 216#64) 8 = BitVec.ofNat 64 j) :
    WitnessAt p lib H fs kind v l r m start a b d size c ins bs j wits k rest out := by
  have ⟨_, frame, feed, pair, since, later, block, done, todo, progress, argument, first, last, _,
    _, low, high⟩ := s
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have wide : ∀ q ∈ qs, Part q (r 4 - 4824#64, 4832) := fun q mem =>
    (inside q mem).trans (by region)
  have stored : Changes [(r 4 - 4824#64, 4832)] heap out :=
    changes_parts stores (by simpa using wide)
  have step := Since.changes (H := H) stored (by simpa using since.owned owns.stack)
  have apart : Apart (d, 104 * ins.length) (r 4 - 4824#64, 4832) := block.apart owns.stack
  have avoid : ∀ q ∈ [] ++ [(r 4 - 4824#64, 4832)], ∀ z, Hits q z →
      Far H m d (104 * ins.length) z := by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun z hit => .inl (owns.stack.hit (r := (r 4 - 4824#64, 4832)) hit)
  have row (j : Nat) (lt : j < ins.length) : Copy heap out (d + BitVec.ofNat 64 (104 * j))
      (d + BitVec.ofNat 64 (104 * j)) 104 := by
    have part : Part (d + BitVec.ofNat 64 (104 * j), 104) (d, 104 * ins.length) :=
      part_slice (by omega)
    exact changes_copy stored (by simpa using ((apart.mono part)).symm)
  have low' : Copy heap out (r 4 - 256#64) (r 4 - 256#64) 32 :=
    changes_copy stores fun q mem => (spared q mem).2.1
  have high' : Copy heap out (r 4 - 208#64) (r 4 - 208#64) 144 :=
    changes_copy stores fun q mem => (spared q mem).2.2
  have argument' : readLE out (r 4 - 304#64) 8 = r 7 := by
    have part : Copy heap out (r 4 - 304#64) (r 4 - 304#64) 8 :=
      changes_copy stores fun q mem => (spared q mem).1
    clear low high low' high'
    x_fact
  have first' : readLE out (r 4 - 120#64) 8 = d := by
    have part := copy_slice (o := 88) (k := 8) high' (by omega)
    rw [show r 4 - 208#64 + BitVec.ofNat 64 88 = r 4 - 120#64 by bv_omega] at part
    clear low high low' high'
    x_fact
  have last' : readLE out (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.length) := by
    have part := copy_slice (o := 96) (k := 8) high' (by omega)
    rw [show r 4 - 208#64 + BitVec.ofNat 64 96 = r 4 - 112#64 by bv_omega] at part
    clear low high low' high'
    x_fact
  have same : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy stores fun q mem =>
      (show Apart (r 4 - 312#64, 248) (r 4 - 64#64, 72) by region).mono (inside q mem)
  refine ⟨env, frame.copied same, feed.since step (by simpa using by region)
      (by simpa using by region), pair.since step (by simpa using by region),
    since.inside step (by simpa [Covered] using .inr (by region)),
    later.inside step (by simpa [Covered] using .inr (.inr (by region))), block.since step,
    fun j lt => ?_, fun j lt le => (todo j lt le).since step avoid (.copy (row j lt)), progress,
    argument', first', last', offset, count, copy_trans low' low, copy_trans high' high⟩
  have lt' : j < ins.length := by
    rw [List.length_zipWith] at lt
    omega
  exact (done j lt).since step avoid (.copy (row j lt'))

/-- One round of the loop is over. The witness stack of the current input is
read, or the decoder has refused it. -/
def WitnessDone (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m start : Memory) (a b d : Word) (size most : Nat) (ins : List TxIn)
    (bs : List UInt8) (wits : List WitnessStack) (k : Nat) (t : State) : Prop :=
  (∃ y rest c, WitnessAt p lib H fs kind v l r m start a b d size c ins bs wits.length
      (wits ++ [y]) k rest t.mem ∧ c + 3 * rest.length ≤ most ∧
    t.pc = coreAMD64ReadTxBase + 2261#64 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧
    Forward t.regs) ∨
  (decodeElems (α := WitnessStack) ins.length bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
-- The run behind the reader of the stack is long.
/-- One round of the loop. The start of the inputs is in RAX. -/
theorem witnessRound (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m) (whole : Room H m all)
    (enough : most + 100 + scriptRoom ≤ all)
    (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs wits.length wits (k + 1) rest
      heap) (paid : c + 3 * rest.length ≤ most) (u0 : u 0 = d) (u4 : u 4 = r 4 - 312#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1102#64, u, g, heap, fs⟩
      (WitnessDone p lib H fs kind v l r m start a b d size most ins bs wits k) := by
  have inside := s.inside
  have more : wits.length < ins.length := by have := s.progress.count; omega
  have ⟨_, zero1, zero2, zero3⟩ := (s.todo wits.length more le_rfl).body
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have offset := s.offset
  have counted := s.count
  have stack := site.stack
  have object : Owned (reads p) (writes p) 8
      (d + BitVec.ofNat 64 (104 * wits.length) + 80#64, 24) := by
    have row := owned_row (step := 104) s.block.owned more (by decide)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := row.aligned
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
      omega
    · exact (shown_slice (o := 80) row.toShown (by decide)).read
    · exact (owned_slice (o := 80) row (by decide)).write
  have place := site.reader owns s.block inside object
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 288#64, 8)] heap out ∧
    readLE out (r 4 - 288#64) 8 = d + BitVec.ofNat 64 (104 * wits.length) ∧
    ParseHost p lib H fs kind v out) ⟨by region, by x_fact, env⟩
    fun m1 ⟨stores, slot, env⟩ => ?_
  have counters : Copy heap m1 (r 4 - 224#64) (r 4 - 224#64) 16 :=
    changes_copy stores (by simpa using by region)
  have s1 := s.stored site owns env stores (j := wits.length) (by simpa using by region)
    (by simpa using ⟨by region, by region, by region⟩)
    (by
      have part := copy_slice (o := 0) (k := 8) counters (by omega)
      simp only [BitVec.add_zero] at part
      x_fact)
    (by
      have part := copy_slice (o := 8) (k := 8) counters (by omega)
      rw [show r 4 - 224#64 + BitVec.ofNat 64 8 = r 4 - 216#64 by bv_omega] at part
      x_fact)
  have ⟨_, one, two, three⟩ := (s1.todo wits.length more le_rfl).body
  have used : ReaderOwns H r a b (d + BitVec.ofNat 64 (104 * wits.length) + 80#64) size 4824
      4832 24 m1 := ⟨s1.since.owned owns.stack, taken_part s1.block.taken inside,
    s1.since.owned owns.stream, s1.since.owned owns.bytes, s1.since.owned owns.pair⟩
  have room : Room H m1 (2 * rest.length + 100 + scriptRoom) :=
    whole.after s1.since (by omega)
  refine (readItems env place used s1.frame s1.feed s1.pair s1.argument
    (by rw [BitVec.add_sub_cancel]; exact slot) one two three room (by x_fact)
    (by simpa [Forward, put] using df)).bind fun t done => .done ?_
  rcases done with ⟨y, rest', one, took, env, frame, feed, pair, step, same, argument, made, at_,
    tls, t4, td⟩ | ⟨none, thrown⟩
  · exact .inl ⟨y, rest', _, s1.next owns env one (by omega) frame feed pair step same argument
      made, by unfold cost; omega, at_, tls, t4, td⟩
  · exact .inr ⟨s.progress.stuck none, thrown⟩

/-- All witness stacks are read, or the decoder has refused one. -/
def WitnessesRead (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m start : Memory) (a b d : Word) (size most : Nat) (ins : List TxIn)
    (bs : List UInt8) (t : State) : Prop :=
  (∃ wits rest c, WitnessAt p lib H fs kind v l r m start a b d size c ins bs ins.length wits 0
      rest t.mem ∧ c + 3 * rest.length ≤ most ∧ t.pc = coreAMD64ReadTxBase + 2333#64 ∧
    t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs ∧ t.regs 0 = d ∧
    t.regs 2 = BitVec.ofNat 64 ins.length) ∨
  (decodeElems (α := WitnessStack) ins.length bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem witnessTurn (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m)
    (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs n wits k rest heap)
    (more : n < ins.length) (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2261#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if n + 1 < ins.length then coreAMD64ReadTxBase + 1102#64
        else coreAMD64ReadTxBase + 2333#64) ∧
      WitnessAt p lib H fs kind v l r m start a b d size c ins bs (n + 1) wits k rest t.mem ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs ∧ t.regs 0 = d ∧
      (¬n + 1 < ins.length → t.regs 2 = BitVec.ofNat 64 ins.length) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have stack := site.stack
  have offset := s.offset
  have counted := s.count
  have first := s.first
  have last := s.last
  have low := s.block.low
  have code' := code .readTx
  x_run code'
  have next : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add _ _).symm
  have step : BitVec.ofNat 64 (104 * n) + 104#64 = BitVec.ofNat 64 (104 * (n + 1)) := by
    rw [Nat.mul_succ]
    exact (BitVec.ofNat_add _ _).symm
  rw [next, step] at env ⊢
  rw [add_sub_cancel_word, input_count (by omega)]
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(r 4 - 224#64, 8), (r 4 - 216#64, 8)] heap out ∧
    readLE out (r 4 - 224#64) 8 = BitVec.ofNat 64 (104 * (n + 1)) ∧
    readLE out (r 4 - 216#64) 8 = BitVec.ofNat 64 (n + 1) ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, env⟩ fun m1 ⟨stores, offset, counted, env⟩ => ?_
  have s1 := s.stored site owns env stores (j := n + 1)
    (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨⟨by region, by region, by region⟩, by region, by region, by region⟩)
    offset counted
  refine leads_branch (fun again => ?_) fun last => ?_
  · exact .done ⟨by rw [ite_eq_left again]; rfl, s1, rfl, by x_fact, by simpa [Forward, put] using
      df,
      by x_fact, fun no => absurd again no⟩
  have pos : 0 < ins.length := by omega
  have code' := env.code .readTx
  x_run code' 2333
  refine leads_branch (fun none => ?_) fun some => ?_
  · have := ofNat_zero (by omega) none
    omega
  have last : ¬n + 1 < ins.length := last
  exact .done ⟨by rw [ite_eq_right last]; rfl, s1, rfl, by x_fact,
    by simpa [Forward, put] using df, by x_fact, fun _ => by x_fact⟩

/-- The loop over the inputs. -/
theorem witnessLoop (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m) (whole : Room H m all)
    (enough : most + 100 + scriptRoom ≤ all)
    (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs wits.length wits (k + 1) rest
      heap) (paid : c + 3 * rest.length ≤ most) (u0 : u 0 = d) (u4 : u 4 = r 4 - 312#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1102#64, u, g, heap, fs⟩
      (WitnessesRead p lib H fs kind v l r m start a b d size most ins bs) := by
  induction k generalizing wits rest c u g heap with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    refine (witnessRound site owns whole enough s paid u0 u4 df).bind fun t done => ?_
    obtain ⟨pc, w, g1, m1, f1⟩ := t
    rcases done with ⟨y, rest', c', s', paid', at_, tls, w4, wd⟩ | wrong
    swap
    · exact .done (.inr wrong)
    dsimp only at s' at_ tls w4 wd
    subst at_ tls
    have total := s'.progress.count
    have grown : (wits ++ [y]).length = wits.length + 1 := by simp
    refine (witnessTurn site owns s' (by omega) w4 wd).bind fun t done => ?_
    obtain ⟨pc, w, g2, m2, f2⟩ := t
    obtain ⟨at_, s2, tls, w4, wd, w0, count⟩ := done
    dsimp only at at_ s2 tls w4 wd w0 count
    subst at_ tls
  · have over : ¬wits.length + 1 < ins.length := by omega
    have w2 := count over
    rw [ite_eq_right over]
    rw [show wits.length + 1 = ins.length by omega] at s2
    exact .done (.inl ⟨_, _, _, s2, paid', rfl, rfl, w4, wd, w0, w2⟩)
  · rw [ite_eq_left (by omega)]
    rw [← grown] at s2
    exact ih s2 paid' w0 w4 wd

end BtcLean.Impl.ISA.X86.Parse
