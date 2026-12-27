import BtcLean.Impl.ISA.RV64.Parse.HeadPrevious

/-!
  # The time of a header in Core's block reader on RV64

  Checked claims:
  * `headTime`: the function copies the four bytes of the time from the stream to
    its stack, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d off : Word}
  {size k : Nat} {bs : List UInt8} {m heap m1 out : Memory} {r u : Nat → Word}

/-- The four bytes of the header behind the first `k` are at `d` on the stack,
and the stream is behind them. The memory was `heap` before that. -/
def WordTaken (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b : Word) (size : Nat) (bs : List UInt8) (k : Nat) (d off : Word)
    (heap : Memory) (t : State) : Prop :=
  (k + 4 ≤ bs.length ∧ t.pc = coreRV64ReadBlockBase + off ∧ HeadRegs r cell a t.regs ∧
    ParseHost p lib H cell kind v t.mem ∧ Since H [] [(a, 32), (d, 4)] 0 heap t.mem ∧
    StreamAt p H a b size ((bs.drop k).drop 4) t.mem ∧
    Spells d ((bs.drop k).take 4) t.mem) ∨ (bs.length < 80 ∧ Thrown t)

/-- The state behind the stores to the stream. -/
theorem word_taken {pos j : Nat} (s : HeadMid p lib H cell kind v r m a b size bs k heap)
    (site : BlockSite p r a b size) (long : k + 4 ≤ bs.length)
    (inside : Part (d, 4) (r 2 - 5264#64, 5264))
    (step : Since H [] [(d, 4)] 0 heap m1) (own : H.Owned m1 d 4)
    (text : Spells d ((bs.drop k).take 4) m1) (fit : pos + (bs.drop k).length ≤ size)
    (spells : Spells (b + BitVec.ofNat 64 pos) (bs.drop k) heap)
    (env : ParseHost p lib H cell kind v out) (stores : Changes [(a, 32)] m1 out)
    (first : readLE out a 8 = b)
    (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + ((bs.drop k).length - 4)))
    (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
    (place : j = pos + 4 ∨ j = 0 ∧ (bs.drop k).length = 4) (regs : HeadRegs r cell a u) :
    WordTaken p lib H cell kind v r a b size bs k d off heap
      ⟨coreRV64ReadBlockBase + off, u, out⟩ := by
  have ⟨place', objectTaken, dataTaken, _⟩ := s.feed
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have written := Since.changes (H := H) stores (by simpa using step.owned objectTaken)
  have both : Since H [] [(a, 32), (d, 4)] (0 + 0) heap out :=
    (step.parts (by simp [Part.refl])).after written (by simp [Covered, Part.refl])
  exact .inl ⟨long, rfl, regs, env, both, StreamBlock.advance place' spells fit
    (by rw [List.length_drop]; omega) (copy_trans (written.copy (step.owned dataTaken)
      (by simpa using place'.off)) (step.copy dataTaken (by simpa using two.mono inside)))
    (both.owned objectTaken) (both.owned dataTaken) first last next place,
    text.copied (written.copy own (by simpa using (one.mono inside).symm)) (by simp)⟩

set_option maxRecDepth 65536 in
/-- The time. -/
theorem headTime (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (left : Room H m (failRoom + 1))
    (s : HeadMid p lib H cell kind v r m a b size bs 68 heap) (regs : HeadRegs r cell a u) :
    Leads p lib ⟨coreRV64ReadBlockBase + 312#64, u, heap⟩
      (WordTaken p lib H cell kind v r a b size bs 68 (r 2 - 128#64) 428#64 heap) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := s.feed
  unfold streamLimit at limit
  have enough := s.enough
  have fit' := fit
  rw [List.length_drop] at fit slast
  have ⟨u2, u8, u9, u18, u19, kept⟩ := regs
  have low := s.since.owned owns.stack
  have left := left.still s.since
  have code' := code .readBlock
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => by omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun long => ?_
  · rv_fail .readBlock using code fail from low, left
    exact .inr ⟨by omega, thrown⟩
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 5264#64, 5264) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  have spells' := spells
  rv_run code' 390
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 422
  refine leads_pause (known := fun out => Changes [(r 2 - 128#64, 4)] heap out ∧
    Copy heap out (r 2 - 128#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have mine := step.owned (taken_part low (b := r 2 - 128#64) (k := 4) (by region))
  have text : Spells (r 2 - 128#64) ((bs.drop 68).take 4) m1 :=
    (spells.take 4).copied copied (by simp)
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have code' := code .readBlock
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 72 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 428
    refine .done (word_taken (j := 0) s site (by omega) (by region) step mine text fit' spells' env
      (by region) (by rv_fact) ?_ (by rv_fact) (.inr ⟨rfl, by rw [List.length_drop, full]⟩)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)
    rv_fact
    simp [full]
  · rv_run code' 428
    refine .done (word_taken (j := pos + 4) s site (by omega) (by region) step mine text fit'
      spells' env (by region) (by rv_fact) ?_ (by rv_fact) (.inl rfl)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)
    rv_fact
    rw [List.length_drop, show pos + 4 + (bs.length - 68 - 4) = pos + (bs.length - 68) by omega]

end BtcLean.Impl.ISA.RV64.Parse
