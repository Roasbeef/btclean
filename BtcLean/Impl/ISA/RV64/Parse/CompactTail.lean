import BtcLean.Impl.ISA.RV64.Parse.DecodeWord
import BtcLean.Impl.ISA.RV64.Parse.StreamRead

/-!
  # The rest of a CompactSize in Core on RV64

  `ReadCompactSize` looks at the first byte. A small byte is the number.
  Otherwise two, four or eight more bytes hold the number.

  Checked claims:
  * `sizeTail`: the run behind the first byte returns the decoded number, or
    throws if the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind a b : Word}
  {size : Nat} {bs t rest : List UInt8} {h : UInt8} {x : UInt64} {v : Word} {m heap : Memory}
  {r u : Nat → Word}

/-- The registers that the function saved below its caller's stack, and the copy
`v` of the guard. -/
structure CompactFrame (r : Nat → Word) (v : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The guard. -/
  sg : readLE heap (r 2 - 40#64) 8 = v

/-- The frame survives a copy. -/
theorem CompactFrame.copied (h : CompactFrame r v m)
    (same : Copy m heap (r 2 - 40#64) (r 2 - 40#64) 40) : CompactFrame r v heap := by
  obtain ⟨s1, s8, s9, s18, sg⟩ := h
  constructor <;> rv_fact

/-- What the caller of `ReadCompactSize` provides besides the stream. -/
structure CompactSite (p : Permissions) (r : Nat → Word) (a b : Word) (size : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288)
  /-- The stream is not on this stack. -/
  one : Apart (r 2 - 4288#64, 4288) (a, 32)
  /-- Its bytes are not on this stack either. -/
  two : Apart (r 2 - 4288#64, 4288) (b, size)

/-- The outcome of `ReadCompactSize`. -/
abbrev CompactRead {p : Permissions} (H : Heap (Data p)) (r : Nat → Word) (m : Memory)
    (a b : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H ⟨coreRV64ReadCompactBase, r, m⟩ a b size [(a, 32), (r 2 - 4288#64, 4288)] bs
    (readSize bs) fun x q _ => q 10 = x.toBitVec ∧ x.toNat ≤ sizeLimit

private theorem short_two (few : takeBytes 2 t = none) : readSize (253 :: t) = none :=
  size_short (.inl (takeBytes_none few)) (.inl rfl)

private theorem short_four (few : takeBytes 4 t = none) : readSize (254 :: t) = none :=
  size_short (.inr ⟨rfl, takeBytes_none few⟩) (.inr rfl)

set_option maxRecDepth 65536 in
/-- The end of the function. The number is in A0. -/
private theorem sizeLeave (host : Host p lib cell heap) (known : GuardIs p cell v heap)
    (code : Linked p CoreParseRV64.image heap) (site : CompactSite p r a b size)
    (frame : CompactFrame r v heap) (feed : StreamAt p H a b size rest heap)
    (found : readSize bs = some (x, rest)) (less : rest.length ≤ bs.length)
    (since : Since H [] [(a, 32), (r 2 - 4288#64, 4288)] (cost bs rest) m heap)
    (u2 : u 2 = r 2 - 112#64) (u9 : u 9 = cell) (u10 : u 10 = x.toBitVec)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64ReadCompactBase + 150#64, u, heap⟩
      (CompactRead H r m a b size bs) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, one, two⟩ := site
  have ⟨s1, s8, s9, s18, sg⟩ := frame
  have ⟨_, value⟩ := known
  have code' := code .readCompact
  rv_run code'
  rv_run code'
  exact parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps) found less since feed
    ⟨by rv_fact, size_limit found⟩

set_option maxRecDepth 65536 in
/-- The run behind the first byte `h`. The stream has the bytes `t` left. -/
theorem sizeTail (host : Host p lib cell heap) (fail : FailHost p H lib kind heap)
    (known : GuardIs p cell v heap) (code : Linked p CoreParseRV64.image heap)
    (site : CompactSite p r a b size) (stackTaken : H.Owned heap (r 2 - 4288#64) 4288)
    (feed : StreamAt p H a b size t heap) (room : Room H heap t (failRoom + 1))
    (frame : CompactFrame r v heap)
    (since : Since H [] [(a, 32), (r 2 - 4288#64, 4288)] 0 m heap)
    (u2 : u 2 = r 2 - 112#64) (u8 : u 8 = 1#64) (u9 : u 9 = cell) (u10 : u 10 = a)
    (u15 : u 15 = BitVec.ofNat 64 h.toNat)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64ReadCompactBase + 140#64, u, heap⟩
      (CompactRead H r m a b size (h :: t)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, one, two⟩ := site
  have lt := h.toNat_lt
  have code' := code .readCompact
  rv_run code'
  refine leads_branch (fun wide => ?_) fun small => ?_
  · have wide : 253 ≤ h.toNat := by bv_omega
    rv_run code'
    refine leads_branch (fun is => ?_) fun no => ?_
    · obtain rfl : h = 253 := UInt8.toNat_inj.mp (word_is (v := 253#64) (by omega) is)
      rv_run code'
      refine leads_since (H := H) (S := [(r 2 - 4288#64, 4288)]) (by simpa using stackTaken)
        (by region) fun now => ?_
      have stackTaken := now.owned stackTaken
      rv_read (leads_streamRead (n := 2) (d := r 2 + 18446744073709551514#64)
        (feed := feed.since now (by simpa using one) (by simpa using two))
        (stackTaken := taken_part stackTaken (by rv_side))
        (dstTaken := taken_part stackTaken (by rv_side)) (room := room.same now))
        or (fun none _ thrown => .inr ⟨short_two none, thrown⟩)
        with x rest q m2 found less same step feed2 out
      obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
      have frame : CompactFrame r v m2 := frame.copied (copy_trans
        (step.copy (taken_part stackTaken (by region))
          (by simpa using ⟨by region, by region, by region⟩))
        (changes_copy (rs := [(r 2 - 112#64, 72)]) (by region) (by simpa using by region)))
      have code' := code .readCompact
      rv_run code' 150
      have number := size_two enough out
      rw [← readLE_toNat _ _ (by decide)] at number
      have all := (since.after now (by region)).after step (by region)
      refine leads_branch (fun wide => ?_) fun small => ?_
      · refine sizeLeave host known code site frame feed2
          (number.trans (ite_eq_left (by bv_omega))) (by simp; omega) (all.less ?_)
          (by rv_fact) (by rv_fact) ?_ (by rv_keeps)
        · simp [cost]
          omega
        · rv_fact
          exact BitVec.eq_of_toNat_eq (by simp)
      · have none := number.trans (ite_eq_right (by bv_omega))
        rv_fail .readCompact using code fail from step.owned stackTaken,
          ((room.same now).next step less).some
        exact .inr ⟨none, thrown⟩
    · rv_run code'
      refine leads_branch (fun is => ?_) fun no' => ?_
      · obtain rfl : h = 254 := UInt8.toNat_inj.mp (word_is (v := 254#64) (by omega) is)
        rv_run code'
        refine leads_since (H := H) (S := [(r 2 - 4288#64, 4288)]) (by simpa using stackTaken)
          (by region) fun now => ?_
        have stackTaken := now.owned stackTaken
        rv_read (leads_streamRead (n := 4) (d := r 2 + 18446744073709551516#64)
          (feed := feed.since now (by simpa using one) (by simpa using two))
          (stackTaken := taken_part stackTaken (by rv_side))
          (dstTaken := taken_part stackTaken (by rv_side)) (room := room.same now))
          or (fun none _ thrown => .inr ⟨short_four none, thrown⟩)
          with x rest q m2 found less same step feed2 out
        obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
        have frame : CompactFrame r v m2 := frame.copied (copy_trans
          (step.copy (taken_part stackTaken (by region))
            (by simpa using ⟨by region, by region, by region⟩))
          (changes_copy (rs := [(r 2 - 112#64, 72)]) (by region) (by simpa using by region)))
        have code' := code .readCompact
        rv_run code' 150
        have number := size_four enough out
        rw [← readLE_toNat _ _ (by decide)] at number
        have all := (since.after now (by region)).after step (by region)
        refine leads_branch (fun small => ?_) fun wide => ?_
        · have none := number.trans (ite_eq_right (by bv_omega))
          rv_fail .readCompact using code fail from step.owned stackTaken,
            ((room.same now).next step less).some
          exact .inr ⟨none, thrown⟩
        rv_run code' 150
        rv_run code' 150
        refine leads_branch (fun large => ?_) fun fits => ?_
        · have none := number.trans (ite_eq_right (by unfold sizeLimit; bv_omega))
          rv_fail .readCompact using code fail from step.owned stackTaken,
            ((room.same now).next step less).some
          exact .inr ⟨none, thrown⟩
        rv_run code' 150
        refine sizeLeave host known code site frame feed2
          (number.trans (ite_eq_left (by unfold sizeLimit; bv_omega))) (by simp; omega)
          (all.less ?_) (by rv_fact) (by rv_fact) ?_ (by rv_keeps)
        · simp [cost]
          omega
        · rv_fact
          exact BitVec.eq_of_toNat_eq (by simp)
      · have : h.toNat ≠ 253 := fun eq => no (by rw [eq])
        have : h.toNat ≠ 254 := fun eq => no' (by rw [eq])
        obtain rfl : h = 255 := UInt8.toNat_inj.mp (by
          change _ = 255
          omega)
        rv_run code'
        refine leads_since (H := H) (S := [(r 2 - 4288#64, 4288)]) (by simpa using stackTaken)
          (by region) fun now => ?_
        have stackTaken := now.owned stackTaken
        rv_read (leads_streamRead (n := 8) (d := r 2 + 18446744073709551520#64)
          (feed := feed.since now (by simpa using one) (by simpa using two))
          (stackTaken := taken_part stackTaken (by rv_side))
          (dstTaken := taken_part stackTaken (by rv_side)) (room := room.same now))
          or (fun none _ thrown => .inr ⟨size_eight, thrown⟩)
          with x rest q m2 found less same step feed2 out
        obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
        have frame : CompactFrame r v m2 := frame.copied (copy_trans
          (step.copy (taken_part stackTaken (by region))
            (by simpa using ⟨by region, by region, by region⟩))
          (changes_copy (rs := [(r 2 - 112#64, 72)]) (by region) (by simpa using by region)))
        have code' := code .readCompact
        rv_run code' 150
        refine leads_branch (fun small => ?_) fun wide => ?_
        · rv_fail .readCompact using code fail from step.owned stackTaken,
            ((room.same now).next step less).some
          exact .inr ⟨size_eight, thrown⟩
        rv_run code' 150
        rv_fail .readCompact using code fail from step.owned stackTaken,
          ((room.same now).next step less).some
        exact .inr ⟨size_eight, thrown⟩
  · have less : h.toNat < 253 := by bv_omega
    rv_run code' 150
    exact sizeLeave host known code site frame feed (size_small less) (by simp)
      (since.less (Nat.zero_le _)) (by rv_fact) (by rv_fact)
      (by rv_fact; exact BitVec.eq_of_toNat_eq (by simp)) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Parse
