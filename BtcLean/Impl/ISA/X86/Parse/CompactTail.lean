import BtcLean.Impl.ISA.RV64.Parse.CompactTail
import BtcLean.Impl.ISA.X86.Parse.CompactFrame
import BtcLean.Impl.ISA.X86.Parse.CompactSite
import BtcLean.Impl.ISA.X86.Parse.StreamRead

/-!
  # Core's compact size reader on x86-64 behind the first byte

  The first byte is the number, or it says how many bytes of the number follow.

  Checked claims:
  * `sizeTail`: the function returns the decoded number, and it throws if the
    bytes are too few, if a shorter encoding exists or if the number is too
    large.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_trans changes_copy)
open BtcLean.Impl.ISA.RV64.Parse (cost Room failRoom StreamAt takeBytes takeBytes_some
  takeBytes_none GuardIs readSize sizeLimit size_short size_limit size_two
  size_four size_eight size_small)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {kind a b fs v w : Word}
  {size : Nat} {bs t rest : List UInt8} {h : UInt8} {x : UInt64} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags}

/-- The outcome of `ReadCompactSize`. -/
abbrev CompactRead {p : Permissions} (H : Heap (UserData p)) (r : Nat → Word) (f : Flags)
    (m : Memory) (fs a b : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 0 ⟨coreAMD64ReadCompactBase, r, f, m, fs⟩ a b size [(a, 32), (r 4 - 4248#64, 4256)] bs
    (readSize bs) fun x q _ => q 0 = x.toBitVec ∧ x.toNat ≤ sizeLimit

private theorem short_two (few : takeBytes 2 t = none) : readSize (253 :: t) = none :=
  size_short (.inl (takeBytes_none few)) (.inl rfl)

private theorem short_four (few : takeBytes 4 t = none) : readSize (254 :: t) = none :=
  size_short (.inr ⟨rfl, takeBytes_none few⟩) (.inr rfl)

private theorem low_byte (h : UInt8) : ((BitVec.ofNat 64 h.toNat).setWidth 8).toNat = h.toNat := by
  have := h.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The end of the function. The number is in RAX. -/
private theorem sizeLeave (host : Host p lib fs) (known : GuardIs (user p) (fs + 40#64) v heap)
    (code : Linked p CoreParseAMD64.image heap) (site : CompactSite p r w a b size)
    (frame : CompactFrame r v w heap) (feed : StreamAt (user p) H a b size rest heap)
    (found : readSize bs = some (x, rest)) (less : rest.length ≤ bs.length)
    (since : Since H [] [(a, 32), (r 4 - 4248#64, 4256)] (cost 0 bs rest) m heap)
    (from_ : readLE m (r 4) 8 = w)
    (u4 : u 4 = r 4 - 72#64) (df : Forward u) (u0 : u 0 = x.toBitVec)
    (kept : Keeps [12, 13, 14, 15] u r) :
    Leads p lib ⟨coreAMD64ReadCompactBase + 320#64, u, g, heap, fs⟩
      (CompactRead H r f m fs a b size bs) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, one, two⟩ := site
  have ⟨s0, s5, s3, sg⟩ := frame
  have ⟨_, value⟩ := known
  have code' := code .readCompact
  x_run code'
  x_run code'
  exact parsed_back from_.symm (by x_fact) (by x_keeps) (by x_fact) found less since feed
    ⟨by x_fact, size_limit found⟩

set_option maxRecDepth 65536 in
/-- The run behind the first byte `h`. The stream has the bytes `t` left. -/
theorem sizeTail (host : Host p lib fs) (fail : FailHost p H lib kind heap)
    (known : GuardIs (user p) (fs + 40#64) v heap) (code : Linked p CoreParseAMD64.image heap)
    (site : CompactSite p r w a b size) (stackTaken : H.Owned heap (r 4 - 4248#64) 4256)
    (feed : StreamAt (user p) H a b size t heap) (room : Room H heap (failRoom + 1))
    (frame : CompactFrame r v w heap)
    (since : Since H [] [(a, 32), (r 4 - 4248#64, 4256)] 0 m heap)
    (from_ : readLE m (r 4) 8 = w)
    (u4 : u 4 = r 4 - 72#64) (df : Forward u) (u3 : u 3 = 1#64) (u7 : u 7 = a)
    (u0 : u 0 = BitVec.ofNat 64 h.toNat) (kept : Keeps [12, 13, 14, 15] u r) :
    Leads p lib ⟨coreAMD64ReadCompactBase + 161#64, u, g, heap, fs⟩
      (CompactRead H r f m fs a b size (h :: t)) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, one, two⟩ := site
  have ⟨s0, s5, s3, sg⟩ := frame
  have lt := h.toNat_lt
  have code' := code .readCompact
  x_run code'
  refine leads_branch (fun small => ?_) fun wide => ?_
  · have less : h.toNat < 253 := by
      rw [low_byte] at small
      omega
    refine sizeLeave host known code site frame feed (size_small less) (by simp)
      (since.less (Nat.zero_le _)) from_ (by x_fact) (by x_fact) ?_ (by x_keeps)
    rw [u0]
    exact BitVec.eq_of_toNat_eq (by simp)
  · have wide : 253 ≤ h.toNat := by
      rw [low_byte] at wide
      omega
    x_run code'
    refine leads_branch (fun is => ?_) fun no => ?_
    · obtain rfl : h = 253 := UInt8.toNat_inj.mp (by rw [← low_byte, is]; rfl)
      x_run code'
      refine leads_since (H := H) (S := [(r 4 - 4248#64, 4256)]) (by simpa using stackTaken)
        (by region) fun now => ?_
      have stackTaken := now.owned stackTaken
      x_read (leads_streamRead (n := 2) (d := r 4 + 18446744073709551546#64)
        (feed := feed.since now (by simpa using one) (by simpa using two))
        (stackTaken := taken_part stackTaken (by x_side))
        (dstTaken := taken_part stackTaken (by x_side)) (room := room.still now))
        or (fun none _ thrown => .inr ⟨short_two none, thrown⟩)
        with x rest q m2 found less same step feed2 out
      obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
      have frame : CompactFrame r v w m2 := frame.copied (copy_trans
        (step.copy (taken_part stackTaken (by region))
          (by simpa using ⟨by region, by region, by region⟩))
        (changes_copy (rs := [(r 4 - 80#64, 48)]) (by region) (by simpa using by region)))
      have ⟨s0, s5, s3, sg⟩ := frame
      have code' := code .readCompact
      x_run code' 320
      have number := size_two enough out
      rw [← readLE_toNat _ _ (by decide)] at number
      have all := (since.inside now (by region)).inside step (by region)
      refine leads_branch (fun small => ?_) fun wide => ?_
      · have none := number.trans (ite_eq_right (by omega))
        x_fail .readCompact using code fail from step.owned stackTaken,
          (room.still now).still step.free
        exact .inr ⟨none, thrown⟩
      refine sizeLeave host known code site frame feed2
        (number.trans (ite_eq_left (by omega))) (by simp; omega) (all.less ?_) from_
        (by x_fact) (by x_fact) ?_ (by x_keeps)
      · simp [cost]
      · x_fact
        exact BitVec.eq_of_toNat_eq (by simp)
    · x_run code'
      refine leads_branch (fun is => ?_) fun no' => ?_
      · obtain rfl : h = 254 := UInt8.toNat_inj.mp (by rw [← low_byte, is]; rfl)
        x_run code'
        refine leads_since (H := H) (S := [(r 4 - 4248#64, 4256)]) (by simpa using stackTaken)
          (by region) fun now => ?_
        have stackTaken := now.owned stackTaken
        x_read (leads_streamRead (n := 4) (d := r 4 + 18446744073709551548#64)
          (feed := feed.since now (by simpa using one) (by simpa using two))
          (stackTaken := taken_part stackTaken (by x_side))
          (dstTaken := taken_part stackTaken (by x_side)) (room := room.still now))
          or (fun none _ thrown => .inr ⟨short_four none, thrown⟩)
          with x rest q m2 found less same step feed2 out
        obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
        have frame : CompactFrame r v w m2 := frame.copied (copy_trans
          (step.copy (taken_part stackTaken (by region))
            (by simpa using ⟨by region, by region, by region⟩))
          (changes_copy (rs := [(r 4 - 80#64, 48)]) (by region) (by simpa using by region)))
        have ⟨s0, s5, s3, sg⟩ := frame
        have code' := code .readCompact
        x_run code' 320
        have number := size_four enough out
        rw [← readLE_toNat _ _ (by decide)] at number
        have all := (since.inside now (by region)).inside step (by region)
        refine leads_branch (fun wide => ?_) fun small => ?_
        · x_run code' 320
          refine leads_branch (fun fits => ?_) fun large => ?_
          · refine sizeLeave host known code site frame feed2
              (number.trans (ite_eq_left (by unfold sizeLimit; omega))) (by simp; omega)
              (all.less ?_) from_ (by x_fact) (by x_fact) ?_ (by x_keeps)
            · simp [cost]
            · x_fact
              exact BitVec.eq_of_toNat_eq (by simp)
          · x_run code' 320
            have none := number.trans (ite_eq_right (by unfold sizeLimit; omega))
            x_fail .readCompact using code fail from step.owned stackTaken,
              (room.still now).still step.free
            exact .inr ⟨none, thrown⟩
        · have none := number.trans (ite_eq_right (by omega))
          x_fail .readCompact using code fail from step.owned stackTaken,
            (room.still now).still step.free
          exact .inr ⟨none, thrown⟩
      · obtain rfl : h = 255 := by
          have one : h.toNat ≠ 253 := fun eq =>
            no (BitVec.eq_of_toNat_eq (by rw [low_byte, eq]; rfl))
          have two : h.toNat ≠ 254 := fun eq =>
            no' (BitVec.eq_of_toNat_eq (by rw [low_byte, eq]; rfl))
          exact UInt8.toNat_inj.mp (by change _ = 255; omega)
        x_run code'
        refine leads_since (H := H) (S := [(r 4 - 4248#64, 4256)]) (by simpa using stackTaken)
          (by region) fun now => ?_
        have stackTaken := now.owned stackTaken
        x_read (leads_streamRead (n := 8) (d := r 4 + 18446744073709551552#64)
          (feed := feed.since now (by simpa using one) (by simpa using two))
          (stackTaken := taken_part stackTaken (by x_side))
          (dstTaken := taken_part stackTaken (by x_side)) (room := room.still now))
          or (fun none _ thrown => .inr ⟨size_eight, thrown⟩)
          with x rest q m2 found less same step feed2 out
        obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
        have frame : CompactFrame r v w m2 := frame.copied (copy_trans
          (step.copy (taken_part stackTaken (by region))
            (by simpa using ⟨by region, by region, by region⟩))
          (changes_copy (rs := [(r 4 - 80#64, 48)]) (by region) (by simpa using by region)))
        have ⟨s0, s5, s3, sg⟩ := frame
        have code' := code .readCompact
        x_run code' 320
        refine leads_branch (fun small => ?_) fun wide => ?_
        · x_fail .readCompact using code fail from step.owned stackTaken,
            (room.still now).still step.free
          exact .inr ⟨size_eight, thrown⟩
        x_run code' 320
        refine leads_branch (fun small => ?_) fun _ => ?_
        · exfalso
          exact wide (BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (by omega)))
        x_run code' 320
        x_fail .readCompact using code fail from step.owned stackTaken,
          (room.still now).still step.free
        exact .inr ⟨size_eight, thrown⟩

end BtcLean.Impl.ISA.X86.Parse
