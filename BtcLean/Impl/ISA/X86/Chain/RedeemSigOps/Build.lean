import BtcLean.Impl.ISA.X86.Chain.BuiltPush
import BtcLean.Impl.ISA.X86.Chain.CopyIndex
import BtcLean.Impl.ISA.X86.Chain.MallocCalls
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Loop

/-!
# The redeem script that Core builds on x86-64

The function copies the data of the last push into a script object on its stack.

Checked claims:

* `redeemPlace`: the object, or a block of `malloc`, has place for the bytes.
* `redeemCopy`: after the copy loop the object is a script with the bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt HeldVector Since Spells TempPlace TempScript
  add_sub_cancel_word changes_copy changes_frozen ends_apart room_fewer shown_slice taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {r u : Nat → Word} {g : Flags} {b d : Word} {c spent : Nat} {lock sig data : List UInt8}
  {m heap : Memory}

/-- The function has the place `d` for the data of the last push. -/
def RedeemPlaced (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (data : List UInt8) (m : Memory) (spent : Nat) (b : Word) (c : Nat) (d : Word)
    (u : Nat → Word) (heap : Memory) : Prop :=
  u 4 = r 4 - 120#64 ∧ Forward u ∧ u 7 = r 4 - 72#64 ∧ u 3 = b ∧ Keeps [13, 14, 15] u r ∧
    ItemFrame p fs r m heap ∧
      BuiltPush p H (r 4 - 4328#64, 4328) (r 4 - 104#64) (r 4 - 72#64) m spent data b c d heap

set_option maxRecDepth 65536 in
/-- The place for the last push. -/
theorem redeemPlace (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (frame : ItemFrame p fs r m heap)
    (u4 : u 4 = r 4 - 120#64) (df : Forward u) (kept : Keeps [13, 14, 15] u r)
    (few : spent ≤ sig.length) (short : data.length ≤ sig.length)
    (held : HeldVector (user p) H (r 4 - 4328#64, 4328) (r 4 - 104#64) m spent data b c heap) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 171#64, u, g, heap, fs⟩
      (Reached (coreAMD64RedeemSigOpCountBase + 262#64) fs fun q out => ∃ d,
        RedeemPlaced p H fs r data m (spent + data.length) b c d q out ∧ q 0 = d ∧
          q 12 = b + BitVec.ofNat 64 data.length ∧ (q 2).setWidth 32 =
            BitVec.ofNat 32 (if data.length ≤ 28 then data.length else data.length + 29)) := by
  have ⟨link, _, stack, top, taken, lockAt, sigAt, small, room⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le (short.trans small)
  have first := held.vector.first
  have last := held.vector.last
  have code' := frame.code .redeemSigOpCount
  x_run code' 456 262
  rw [add_sub_cancel_word, narrow_ofNat, toNat_small32 (by omega)]
  refine leads_pause (known := fun mid => Changes [(r 4 - 72#64, 32)] heap mid) (by region) ?_
  intro mid stores
  have part : Part (r 4 - 72#64, 32) (r 4 - 4328#64, 4328) := by region
  have more : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
  have mine := taken_part taken more
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have frame := frame.copied host still (changes_copy stores (by simpa using by region))
  have held := held.after (Since.changes stores
    (by simpa using taken_part (held.since.owned mine) part)) still mine (by region) (by simp)
    (by simpa using .inl ⟨part, by region⟩)
  have object : Owned (reads p) (writes p) 8 (r 4 - 72#64, 32) := by region
  clear stores still first last
  have code' := frame.code .redeemSigOpCount
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code' 262
    refine reached ⟨r 4 - 72#64, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps, frame,
      { held with since := held.since.less (by omega) }, .inline object yes part mine, ?_⟩,
      by x_fact, by x_fact, ?_⟩
    · exact ((held.away mine).mono_right ((Part.head (by omega)).trans part)).symm
    rw [ite_eq_left yes]
    x_fact
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · x_run code' 262
    rw [narrow_ofNat, wide_small (by omega)]
    refine leads_pause (known := fun out => Changes [(r 4 - 128#64, 8)] mid out ∧
      readLE out (r 4 - 128#64) 8 = 8614531#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have part : Part (r 4 - 128#64, 8) (r 4 - 4328#64, 4328) := by region
    have still := changes_frozen (p := user p) stores (by simpa using by region)
    have frame := frame.copied host still (changes_copy stores (by simpa using by region))
    have held := held.after (Since.changes stores
      (by simpa using taken_part (held.since.owned mine) part)) still mine (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    clear stores still
    have pos : 0 < data.length := by omega
    have fits := RV64.Chain.units_le pos
    have room' : ∃ k, H.room mid (k + units data.length) := by
      obtain ⟨k, all⟩ := room
      refine ⟨k, held.since.room _ (room_fewer (n := 2 * sig.length - units data.length -
        (spent + 0 + 0)) ?_)⟩
      rwa [show k + units data.length + (spent + 0 + 0) + (2 * sig.length - units data.length -
        (spent + 0 + 0)) = k + 2 * sig.length by omega]
    have short' : data.length ≤ largeLimit := short.trans small
    have code := frame.code
    x_heap (leads_malloc (H := H) (n := data.length) cover) with q out same keeps grant
    rw [show r 4 + 18446744073709547392#64 = r 4 - 4224#64 by bv_omega] at grant
    obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
    rw [q0] at grant
    have low : Part (r 4 - 4224#64, 4096) (r 4 - 4328#64, 4328) := by region
    have step := Since.grant grant
    have frame := frame.copied host same (step.copy
      (taken_part (held.since.owned taken) (by region)) (by simpa using by region))
    have apart := (RV64.Chain.unused_grant grant).apart held.vector.taken
    have before := held.since
    have held := held.after step same mine (by region) (by simp)
      (by simpa using .inl ⟨low, by region⟩)
    have code' := frame.code .redeemSigOpCount
    x_run code' 262
    refine leads_branch (fun yes => absurd yes grant.nonzero) fun _ => ?_
    x_run code' 262 461
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun fin => Changes [(r 4 - 72#64, 12)] out fin ∧
      readLE fin (r 4 - 72#64) 8 = d) ⟨by region, by x_fact⟩ ?_
    rintro fin ⟨stores, ptr⟩
    have part : Part (r 4 - 72#64, 12) (r 4 - 4328#64, 4328) := by region
    have last := Since.changes (H := H) stores
      (by simpa using taken_part (held.since.owned mine) part)
    have still := changes_frozen (p := user p) stores (by simpa using by region)
    have frame := frame.copied host still (changes_copy stores (by simpa using by region))
    have held := held.after last still mine (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    have place : TempPlace (user p) H (r 4 - 4328#64, 4328) m (r 4 - 72#64) data.length d fin :=
      .block grant before (by omega) (by region) mine last ptr
    refine reached ⟨d, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps, frame,
      { held with since := held.since.less (by omega) }, place, apart⟩,
      by x_fact, by x_fact, ?_⟩
    rw [ite_eq_right no]
    x_fact
    rw [← BitVec.ofNat_add, narrow_ofNat]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)

set_option maxRecDepth 65536 in
/-- The copy of the last push. -/
theorem redeemCopy (host : Host p lib fs) (site : RedeemSite p H r lock sig m)
    (short : data.length ≤ sig.length) (at_ : RedeemPlaced p H fs r data m spent b c d u heap)
    (u0 : u 0 = d) (u12 : u 12 = b + BitVec.ofNat 64 data.length)
    (u2 : (u 2).setWidth 32 =
      BitVec.ofNat 32 (if data.length ≤ 28 then data.length else data.length + 29)) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 262#64, u, g, heap, fs⟩
      (Reached (coreAMD64RedeemSigOpCountBase + 304#64) fs fun q out =>
        RedeemPlaced p H fs r data m spent b c d q out ∧
          TempScript (user p) H (r 4 - 72#64) data d out) := by
  obtain ⟨u4, df, u7, u3, kept, frame, push⟩ := at_
  have ⟨link, _, stack, top, taken, _, _, small, _⟩ := site
  have limit : data.length < 2 ^ 30 := (short.trans small).trans_lt (by decide)
  have code' := frame.code .redeemSigOpCount
  x_run code' 288 304
  rw [add_sub_cancel_word]
  refine leads_pause (known := fun mid => Changes [(r 4 - 44#64, 4)] heap mid ∧
    readLE mid (r 4 - 44#64) 4 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length
      else data.length + 29)) ⟨by region, ?_⟩ ?_
  · rw [u2]
    x_fact
    have narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
      BitVec.setWidth_setWidth_of_le x (by decide)
    rw [BitVec.ushiftRight_zero, narrow]
    exact wide_small (by split <;> omega)
  rintro mid ⟨stores, size⟩
  have slot : Owned (reads p) (writes p) 4 (r 4 - 44#64, 4) := by region
  have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using slot.write))
    (changes_copy stores (by simpa using by region))
  have push := push.after stores (by region) slot.write (by region) (by region) (by region)
  clear stores
  have away := push.away (x := r 4 - 32#64) (k := 40) (taken_part taken (by region)) (by region)
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, data.length)] mid out)
      (same : Spells d data out) (q4 : q 4 = r 4 - 120#64) (df : Forward q)
      (q7 : q 7 = r 4 - 72#64) (q3 : q 3 = b) (rest : Keeps [13, 14, 15] q r) :
      RedeemPlaced p H fs r data m spent b c d q out ∧
        TempScript (user p) H (r 4 - 72#64) data d out := by
    have still := changes_frozen (p := user p) stores (by simpa using push.place.own.write)
    have frame := frame.copied host still (changes_copy stores (by simpa using away))
    have size : readLE out (r 4 - 44#64) 4 = readLE mid (r 4 - 44#64) 4 := by
      have := changes_copy stores (a := r 4 - 44#64) (n := 4)
        (by simpa using push.place.off (by region) (by region))
      x_fact
    have push := push.fill stores (by region) (by region)
    exact ⟨⟨q4, df, q7, q3, rest, frame, push⟩, push.place.script (by x_fact) same⟩
  by_cases none : data = []
  · subst none
    rw [ite_eq_left (by simp)]
    exact reached (finish _ _ .refl (fun i lt => absurd lt (Nat.not_lt_zero i)) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact) (by x_keeps))
  have pos : 0 < data.length := List.length_pos_iff.mpr none
  rw [ite_eq_right fun eq => ends_apart pos (by omega) eq.symm]
  have code' := frame.code .redeemSigOpCount
  x_run code' 288
  have source : Shown (reads p) 1 (b, data.length) := by
    have := shown_slice push.held.vector.own.toShown (o := 0) (k := data.length)
      (by have := push.held.vector.fit; omega)
    rwa [BitVec.add_zero] at this
  refine from_there (leads_moveLoop (kept := [4, 7, 13, 14, 15]) (v := u)
    (done := coreAMD64RedeemSigOpCountBase + 304#64) (j := 2) (k := 6) (s := 3) (t := 0) pos
    (fun i u g heap lt same from_ to_ now => ?_) source push.held.vector.same
    (push.off.mono_right (.head push.held.vector.fit)) push.place.own push.place.wrap
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩) ?_
  · obtain ⟨u2, u6, u3, u0, df, same_⟩ := now
    have code' := (frame.code.frozen same) .redeemSigOpCount
    x_run code' 304 288
    refine copied_byte lt (by omega) (by rfl) (by region) (by x_fact; exact clip_byte _ _)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓readPut]
      exact (BitVec.ofNat_add ..).symm
    iterate 4 x_fact
    · x_keeps
  · rintro w g out ⟨stores, same, now⟩
    obtain ⟨w2, w6, w3, w0, df, rest⟩ := now
    exact reached (finish _ _ stores same (by x_fact) df (by x_fact) (by x_fact) (by x_keeps))

end BtcLean.Impl.ISA.X86.Chain
