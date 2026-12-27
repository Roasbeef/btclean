import BtcLean.Impl.ISA.RV64.Parse.CompactTail

/-!
  # Reading a CompactSize in Core on RV64

  `ReadCompactSize` takes one byte from the stream and up to eight more. It
  throws if the stream ends, if a shorter form exists for the same number, and
  if the number is above `MAX_SIZE`.

  Checked claims:
  * `leads_readCompact`: the function returns the number that the decoder of
    the specification gives, and throws exactly if the decoder refuses or the
    number is above the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind a b : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
/-- `ReadCompactSize` with the range check. A0 leads to the pair of the
parameters and the stream. -/
theorem leads_readCompact (host : Host p lib cell m) (fail : FailHost p H lib kind m)
    (code : Linked p CoreParseRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (stackTaken : H.Owned m (r 2 - 4288#64) 4288) (feed : StreamAt p H a b size bs m)
    (pair : Shown p.readable 8 (r 10, 16)) (target : readLE m (r 10 + 8#64) 8 = a)
    (check : r 11 = 1#64) (one : Apart (r 2 - 4288#64, 4288) (a, 32))
    (two : Apart (r 2 - 4288#64, 4288) (b, size)) (room : Room H m bs (failRoom + 1)) :
    Leads p lib ⟨coreRV64ReadCompactBase, r, m⟩ (CompactRead H r m a b size bs) := by
  obtain ⟨v, known⟩ := host.guardIs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨⟨object, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have ⟨_, value⟩ := known
  have site : CompactSite p r a b size := ⟨link, stack, one, two⟩
  have code' := code .readCompact
  rv_run code'
  refine leads_branch (fun no => ?_) fun _ => ?_
  · bv_omega
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by bv_omega)
    rv_fail .readCompact using code fail from stackTaken, room.some
    exact .inr ⟨size_nil, thrown⟩
  obtain - | ⟨h, t⟩ := bs
  · simp at enough
    bv_omega
  simp only [List.length_cons] at fit last enough
  have swap : BitVec.ofNat 64 pos + b = b + BitVec.ofNat 64 pos := BitVec.add_comm _ _
  have head : readLE m (BitVec.ofNat 64 pos + b) 1 = BitVec.ofNat 64 h.toNat := by
    have := spells 0 (by simp)
    simp only [Tokenizer.word, BitVec.add_zero, List.getElem_cons_zero] at this
    rw [swap, readByte, this]
    exact BitVec.eq_of_toNat_eq (by simp)
  have here : Shown p.readable 1 (BitVec.ofNat 64 pos + b, 1) := by
    rw [swap]
    exact shown_slice data (by omega)
  have offStack : Apart (r 2 - 4288#64, 4288) (BitVec.ofNat 64 pos + b, 1) := by
    rw [swap]
    exact two.mono_right (part_slice (by omega))
  have own : ∀ q ∈ [(a, 32), (r 2 - 4288#64, 4288)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, stackTaken⟩
  have tail {heap : Memory} {k : Nat} {u : Nat → Word} (host : Host p lib cell heap)
      (fail : FailHost p H lib kind heap) (known : GuardIs p cell v heap)
      (code : Linked p CoreParseRV64.image heap) (frame : CompactFrame r v heap)
      (changes : Changes [(a, 32), (r 2 - 4288#64, 4288)] m heap) (u2 : u 2 = r 2 - 112#64)
      (u8 : u 8 = 1#64) (u9 : u 9 = cell) (u10 : u 10 = a)
      (u15 : u 15 = BitVec.ofNat 64 h.toNat)
      (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
      (first : readLE heap a 8 = b)
      (last : readLE heap (a + 8#64) 8 = b + BitVec.ofNat 64 (k + ((h :: t).length - 1)))
      (next : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 k)
      (now : k = pos + 1 ∨ k = 0 ∧ (h :: t).length = 1) :
      Leads p lib ⟨coreRV64ReadCompactBase + 140#64, u, heap⟩
        (CompactRead H r m a b size (h :: t)) := by
    have since := Since.changes (H := H) changes own
    have block : Copy m heap b b size := changes_copy changes (by simpa using ⟨off, two⟩)
    have feed := StreamBlock.advance ⟨object, data, off, limit⟩ spells fit (by simp) block
      (since.owned objectTaken) (since.owned dataTaken) first last next now
    refine sizeTail host fail known code site (since.owned stackTaken) feed ?_ frame since u2 u8 u9
      u10 u15 kept
    obtain ⟨k, all⟩ := room.same since
    exact ⟨k + 4, by
      rwa [show k + 4 + (4 * t.length + (failRoom + 1)) =
        k + (4 * (h :: t).length + (failRoom + 1)) by simp; omega]⟩
  rv_run code' 140
  refine leads_branch (fun all => ?_) fun more => ?_
  · have empty : (h :: t).length = 1 := by
      simp only [List.length_cons] at all ⊢
      bv_omega
    rv_run code' 140
    refine leads_branch (fun none => ?_) fun _ => ?_
    · rw [empty] at none
      bv_omega
    rv_run code' 140
    refine tail (k := 0) ‹_› ‹_› ‹_› ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, empty⟩)
    · constructor <;> rv_fact
    all_goals try rv_fact
    simp [empty]
  · rv_run code' 140
    refine tail (k := pos + 1) ‹_› ‹_› ‹_› ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl)
    · constructor <;> rv_fact
    all_goals try rv_fact
    · rw [show pos + 1 + ((h :: t).length - 1) = pos + (h :: t).length by simp; omega]
      rfl
    · rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Parse
