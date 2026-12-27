import BtcLean.Impl.ISA.X86.Parse.CompactTail

/-!
  # Core's compact size reader on x86-64

  `ReadCompactSize` takes a number of one, three, five or nine bytes from the
  stream. It accepts the shortest encoding only, and no number above 32 MiB.

  Checked claims:
  * `leads_readCompact`: the function returns the number that the decoder of
    the specification finds, and it throws if there is none.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word part_slice shown_slice changes_copy)
open BtcLean.Impl.ISA.RV64.Parse (Room failRoom StreamAt StreamBlock streamLimit GuardIs size_nil)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {kind a b fs : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- `ReadCompactSize` with the range check. RDI leads to the pair of the
parameters and the stream. -/
theorem leads_readCompact (host : Host p lib fs) (fail : FailHost p H lib kind m)
    (code : Linked p CoreParseAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4256))
    (stackTaken : H.Owned m (r 4 - 4248#64) 4256) (feed : StreamAt (user p) H a b size bs m)
    (pair : Shown (reads p) 8 (r 7, 16)) (target : readLE m (r 7 + 8#64) 8 = a)
    (check : r 6 = 1#64) (one : Apart (r 4 - 4248#64, 4256) (a, 32))
    (two : Apart (r 4 - 4248#64, 4256) (b, size)) (three : Apart (r 4 - 4248#64, 4256) (r 7, 16))
    (room : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreAMD64ReadCompactBase, r, f, m, fs⟩
      (CompactRead H r f m fs a b size bs) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨⟨object, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (a, 32) at object
  change Shown (reads p) 1 (b, size) at data
  unfold streamLimit at limit
  have known : GuardIs (user p) (fs + 40#64) (readLE m (fs + 40#64) 8) m := ⟨guardFixed, rfl⟩
  have site : CompactSite p r (readLE m (r 4) 8) a b size := ⟨link, stack, one, two⟩
  have code' := code .readCompact
  x_run code'
  refine leads_branch (fun no => ?_) fun _ => ?_
  · bv_omega
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by bv_omega)
    x_fail .readCompact using code fail from stackTaken, room
    exact .inr ⟨size_nil, thrown⟩
  obtain - | ⟨h, t⟩ := bs
  · simp at enough
    bv_omega
  simp only [List.length_cons] at fit last enough
  have head : readLE m (b + BitVec.ofNat 64 pos) 1 = BitVec.ofNat 64 h.toNat := by
    have := spells 0 (by simp)
    simp only [Tokenizer.word, BitVec.add_zero, List.getElem_cons_zero] at this
    rw [readByte, this]
    exact BitVec.eq_of_toNat_eq (by simp)
  have here : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, 1) := shown_slice data (by omega)
  have offStack : Apart (r 4 - 4248#64, 4256) (b + BitVec.ofNat 64 pos, 1) :=
    two.mono_right (part_slice (by omega))
  have own : ∀ q ∈ [(a, 32), (r 4 - 4248#64, 4256)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, stackTaken⟩
  have byte : ((BitVec.ofNat 64 h.toNat).setWidth 8).setWidth 64 = BitVec.ofNat 64 h.toNat := by
    have := h.toNat_lt
    exact BitVec.eq_of_toNat_eq (by simp)
  have tail {heap : Memory} {k : Nat} {u : Nat → Word} {g : Flags}
      (fail : FailHost p H lib kind heap)
      (known : GuardIs (user p) (fs + 40#64) (readLE m (fs + 40#64) 8) heap)
      (code : Linked p CoreParseAMD64.image heap)
      (frame : CompactFrame r (readLE m (fs + 40#64) 8) (readLE m (r 4) 8) heap)
      (changes : Changes [(a, 32), (r 4 - 4248#64, 4256)] m heap) (u4 : u 4 = r 4 - 72#64)
      (df : Forward u) (u3 : u 3 = 1#64) (u7 : u 7 = a) (u0 : u 0 = BitVec.ofNat 64 h.toNat)
      (kept : Keeps [12, 13, 14, 15] u r) (first : readLE heap a 8 = b)
      (last : readLE heap (a + 8#64) 8 = b + BitVec.ofNat 64 (k + ((h :: t).length - 1)))
      (next : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 k)
      (now : k = pos + 1 ∨ k = 0 ∧ (h :: t).length = 1) :
      Leads p lib ⟨coreAMD64ReadCompactBase + 161#64, u, g, heap, fs⟩
        (CompactRead H r f m fs a b size (h :: t)) := by
    have since := Since.changes (H := H) changes own
    have block : Copy m heap b b size := changes_copy changes (by simpa using ⟨off, two⟩)
    have feed := StreamBlock.advance ⟨object, data, off, limit⟩ spells fit (by simp) block
      (since.owned objectTaken) (since.owned dataTaken) first last next now
    exact sizeTail host fail known code site (since.owned stackTaken) feed
      (room.still since) frame since rfl u4 df u3 u7 u0 kept
  x_run code' 161
  refine leads_branch (fun all => ?_) fun more => ?_
  · have empty : (h :: t).length = 1 := by
      simp only [List.length_cons] at all ⊢
      bv_omega
    x_run code' 161
    refine leads_branch (fun none => ?_) fun _ => ?_
    · rw [empty] at none
      bv_omega
    x_run code' 161
    refine tail (k := 0) ‹_› ‹_› ‹_›
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, empty⟩)
    · constructor <;> x_fact
    all_goals try x_fact
    simp [empty]
  · x_run code' 161
    refine tail (k := pos + 1) ‹_› ‹_› ‹_›
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl)
    · constructor <;> x_fact
    all_goals try x_fact
    · rw [show pos + 1 + ((h :: t).length - 1) = pos + (h :: t).length by simp; omega]
      rfl
    · rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.X86.Parse
