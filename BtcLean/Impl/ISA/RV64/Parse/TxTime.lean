import BtcLean.Impl.ISA.RV64.Parse.TxDraft
import BtcLean.Impl.ISA.RV64.Parse.TxFail
import BtcLean.Impl.ISA.RV64.Parse.TxLegacy

/-!
  # The lock time in Core's transaction reader on RV64

  Checked claims:
  * `txTime`: the function copies the last four bytes of the transaction to its
    stack, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c n most all : Nat} {ver : UInt32} {tail rest : List UInt8} {xs : List SegwitInput}
  {ys : List TxOut} {make : UInt32 → Tx} {m heap out : Memory} {r u : Nat → Word}

/-- The next four bytes are at `r 2 - 276` and the stream is behind them. Or the
stream was too short, and the function has thrown. -/
def TxTimed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (heap : Memory) (t : State) : Prop :=
  (4 ≤ rest.length ∧ t.pc = coreRV64ReadTxBase + 390#64 ∧ t.regs 2 = r 2 - 368#64 ∧
    Keeps [3, 4] t.regs r ∧ Spells (r 2 - 276#64) (rest.take 4) t.mem ∧
    TxMid p lib H cell kind v r m a b size o ver c (rest.drop 4) t.mem ∧
    Since H [] [(a, 32), (r 2 - 276#64, 4)] 0 heap t.mem) ∨ (rest.length < 4 ∧ Thrown t)

/-- The state behind the stores to the stream. The stream had reached the byte
`pos`. -/
theorem txTaken {pos j : Nat} {m1 : Memory} (site : TxSite p r a b size)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap) (long : 4 ≤ rest.length)
    (step : Since H [] [(r 2 - 276#64, 4)] 0 heap m1)
    (text : Spells (r 2 - 276#64) (rest.take 4) m1) (feed : StreamAt p H a b size rest m1)
    (at_ : readLE m1 (a + 24#64) 8 = BitVec.ofNat 64 pos) (low : pos + rest.length ≤ size)
    (env : ParseHost p lib H cell kind v out) (stores : Changes [(a, 32)] m1 out)
    (first : readLE out a 8 = b)
    (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 4)))
    (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
    (place : j = pos + 4 ∨ j = 0 ∧ rest.length = 4) (u2 : u 2 = r 2 - 368#64)
    (kept : Keeps [3, 4] u r) :
    TxTimed p lib H cell kind v r m a b size o ver c rest heap
      ⟨coreRV64ReadTxBase + 390#64, u, out⟩ := by
  have ⟨place', objectTaken, dataTaken, pos', fit, _, _, next', spells⟩ := feed
  have limit := place'.small
  unfold streamLimit at limit
  obtain rfl : pos' = pos := by
    have := congrArg BitVec.toNat (next'.symm.trans at_)
    rwa [toNat_small (by omega), toNat_small (by omega)] at this
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have written := Since.changes (H := H) stores (by simpa using objectTaken)
  have both : Since H [] [(a, 32), (r 2 - 276#64, 4)] (0 + 0) heap out :=
    (step.parts (by simp [Part.refl])).after written (by simp [Covered, Part.refl])
  have low := s.since.owned owns.stack
  have mine : H.Owned m1 (r 2 - 276#64) 4 := step.owned (taken_part low (by region))
  have same := written.copy mine (by simpa using by region)
  refine .inl ⟨long, rfl, u2, kept, text.copied same (by simp), ?_, both⟩
  exact s.next site owns both env (StreamBlock.advance place' spells fit long
      (written.copy dataTaken (by simpa using place'.off)) (written.owned objectTaken)
      (written.owned dataTaken) first last next place)
    (by simpa [Covered] using ⟨.inl .refl, .inr (by region)⟩)
    (by simpa using ⟨by region, by region⟩) (by simpa using ⟨by region, by region⟩)

set_option maxRecDepth 65536 in
/-- The stores to the stream behind the copy. -/
theorem txTimeStream {pos : Nat} (site : TxSite p r a b size)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap) (long : 4 ≤ rest.length)
    (step : Since H [] [(r 2 - 276#64, 4)] 0 heap out)
    (text : Spells (r 2 - 276#64) (rest.take 4) out) (env : ParseHost p lib H cell kind v out)
    (feed : StreamAt p H a b size rest out) (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 pos)
    (low : pos + rest.length ≤ size) (u2 : u 2 = r 2 - 368#64) (kept : Keeps [3, 4] u r)
    (u10 : u 10 = b + BitVec.ofNat 64 (pos + rest.length)) (u12 : u 12 = b)
    (u13 : u 13 = BitVec.ofNat 64 (pos + 4)) (u14 : u 14 = a)
    (u11 : u 11 = BitVec.ofNat 64 (pos + rest.length)) :
    Leads p lib ⟨coreRV64ReadTxBase + 384#64, u, out⟩
      (TxTimed p lib H cell kind v r m a b size o ver c rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos', fit, sfirst, slast, next',
    spells⟩ := feed
  unfold streamLimit at limit
  obtain rfl : pos' = pos := by
    have := congrArg BitVec.toNat (next'.symm.trans next)
    rwa [toNat_small (by omega), toNat_small (by omega)] at this
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 390
    refine .done (txTaken (j := 0) site owns s long step text feed next low env (by region)
      (by rv_fact) ?_ (by rv_fact) (.inr ⟨rfl, full⟩) (by rv_fact) (by rv_keeps))
    rv_fact
    simp [full]
  · rv_run code' 390
    refine .done (txTaken (j := pos' + 4) site owns s long step text feed next low env (by region)
      (by rv_fact) ?_ (by rv_fact) (.inl rfl) (by rv_fact) (by rv_keeps))
    rv_fact
    rw [show pos' + 4 + (rest.length - 4) = pos' + rest.length by omega]

set_option maxRecDepth 65536 in
/-- The lock time. -/
theorem txTime (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (left : Room H heap (failRoom + 1)) (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10)
    (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 322#64, u, heap⟩
      (TxTimed p lib H cell kind v r m a b size o ver c rest heap) := by
  have env := s.env
  have feed := s.feed
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have ⟨pairShown, pairTaken, target⟩ := s.pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have low := s.since.owned owns.stack
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun no => ?_) fun _ => ?_
  · have : (BitVec.ofNat 64 pos).toNat = pos := toNat_small (by omega)
    bv_omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · exact (txNoTime env stack low left (by rv_fact)).mono fun t thrown => .inr ⟨by omega, thrown⟩
  have long : 4 ≤ rest.length := by omega
  rv_run code' 352
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 4992#64, 4992) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 384
  refine leads_pause (known := fun out => Changes [(r 2 - 276#64, 4)] heap out ∧
    Copy heap out (r 2 - 276#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have text : Spells (r 2 - 276#64) (rest.take 4) m1 := (spells.take 4).copied copied (by simp)
  exact txTimeStream (pos := pos) site owns s long step text env
    (feed.since step (by simpa using by region) (by simpa using by region)) (by rv_fact) fit
    (by rv_fact) (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
