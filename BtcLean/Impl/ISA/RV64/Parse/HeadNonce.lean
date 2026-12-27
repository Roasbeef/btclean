import BtcLean.Impl.ISA.RV64.Parse.HeadTime

/-!
  # The nonce of a header in Core's block reader on RV64

  Checked claims:
  * `headNonce`: the function copies the four bytes of the nonce from the stream to
    its stack, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The nonce. -/
theorem headNonce (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (left : Room H m (failRoom + 1))
    (s : HeadMid p lib H cell kind v r m a b size bs 76 heap) (regs : HeadRegs r cell a u)
    (u14 : u 14 = 18446744073709551611#64) (u15 : u 15 = readLE heap (a + 24#64) 8) :
    Leads p lib ⟨coreRV64ReadBlockBase + 456#64, u, heap⟩
      (WordTaken p lib H cell kind v r a b size bs 76 (r 2 - 72#64) 568#64 heap) := by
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
  rw [next] at u15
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
  rv_run code' 530
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 562
  refine leads_pause (known := fun out => Changes [(r 2 - 72#64, 4)] heap out ∧
    Copy heap out (r 2 - 72#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have mine := step.owned (taken_part low (b := r 2 - 72#64) (k := 4) (by region))
  have text : Spells (r 2 - 72#64) ((bs.drop 76).take 4) m1 :=
    (spells.take 4).copied copied (by simp)
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have code' := code .readBlock
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 80 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 568
    refine .done (word_taken (j := 0) s site (by omega) (by region) step mine text fit' spells' env
      (by region) (by rv_fact) ?_ (by rv_fact) (.inr ⟨rfl, by rw [List.length_drop, full]⟩)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)
    rv_fact
    simp [full]
  · rv_run code' 568
    refine .done (word_taken (j := pos + 4) s site (by omega) (by region) step mine text fit'
      spells' env (by region) (by rv_fact) ?_ (by rv_fact) (.inl rfl)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)
    rv_fact
    rw [List.length_drop, show pos + 4 + (bs.length - 76 - 4) = pos + (bs.length - 76) by omega]

end BtcLean.Impl.ISA.RV64.Parse
