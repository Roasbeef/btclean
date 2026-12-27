import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Place
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# The redeem script that Core builds

After the walk over the script that spends, `CScript::GetSigOpCount(const
CScript&)` copies the data of the last push into a new script object on its
stack.

Checked claims:

* `redeemPlace`: the object, or a block of `malloc`, has place for the bytes.
* `redeemCopy`: the copy loop fills the place, so the object is the redeem
  script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {b cell d s : Word} {c spent : Nat} {lock sig data : List UInt8} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The place for the last push. -/
theorem redeemPlace (cover : lib.Covers (heapLibrary H)) (site : RedeemSite p H r lock sig m)
    (saved : RedeemSaved p lib cell r heap) (u2 : u 2 = r 2 - 160#64) (u22 : u 22 = cell)
    (kept : Keeps [3, 4, 24, 25, 26, 27] u r) (few : spent ≤ sig.length)
    (short : data.length ≤ sig.length)
    (held : HeldVector p H (r 2 - 4368#64, 4368) (r 2 - 144#64) m spent data b c heap) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 136#64, u, heap⟩
      (Reached (coreRV64RedeemSigOpCountBase + 194#64) fun q out => ∃ d, q 15 = d ∧
        RedeemPlace p lib H cell r m (spent + data.length) data b c d q out) := by
  obtain ⟨link, stack, taken, lockAt, sigAt, small, room⟩ := site
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le (short.trans small)
  have first := held.vector.first
  have last := held.vector.last
  have code' := saved.code .redeemSigOpCount
  rv_run code' 194
  rw [add_sub_cancel_word, sext_word (by omega), toNat_small (by omega)]
  -- The stores before the test.
  refine leads_pause (known := fun mid => Changes [(r 2 - 120#64, 32)] heap mid)
    (by region) ?_
  rintro mid stores
  have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
  have part : Part (r 2 - 120#64, 32) (r 2 - 4368#64, 4368) := by region
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied same (changes_copy stores (by simpa using by region))
  have held := held.after (Since.changes stores (by simpa using taken_part mine part)) same taken
    (by region) (by simp) (by simpa using .inl ⟨part, by region⟩)
  clear stores
  have code' := saved.code .redeemSigOpCount
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code' 194
    refine reached ⟨r 2 - 120#64, by rv_fact, ?_⟩
    have own : Owned p.readable p.writable 1 (r 2 - 120#64, data.length) := by
      have := owned_slice (o := 0) (k := data.length) (show Owned p.readable p.writable 8
        (r 2 - 120#64, 32) by region) (by omega)
      rwa [BitVec.add_zero] at this
    have wrap : (r 2 - 120#64).toNat + data.length < 2 ^ 64 := by
      have room := stack.read.1
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at room ⊢
      omega
    constructor
    case saved => exact saved
    case held => exact { held with since := held.since.less (by omega) }
    case own => exact own
    case wrap => exact wrap
    case place => exact .inl ⟨yes, rfl⟩
    case u18 =>
      rw [ite_eq_left yes]
      rv_fact
    all_goals rv_fact
  · rv_run code' 194
    rw [up_down (by omega)]
    have host := saved.host
    have pos : 0 < data.length := by omega
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
    have room' : ∃ k, H.room mid (k + units data.length) := by
      obtain ⟨k, all⟩ := room
      refine ⟨k, held.since.room _ (room_fewer (n := 2 * sig.length - units data.length -
        (spent + 0)) ?_)⟩
      have := units_le (n := data.length) (by omega)
      rw [show k + units data.length + (spent + 0) + (2 * sig.length - units data.length -
        (spent + 0)) = k + 2 * sig.length by omega]
      exact all
    have short' : data.length ≤ largeLimit := short.trans small
    rv_heap (leads_malloc (n := data.length) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 160#64 - 4096#64, 4096)] mid out data.length (q 10) := by
      assumption
    rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have low : Part (r 2 - 4256#64, 4096) (r 2 - 4368#64, 4368) := by region
    have new := unused_grant grant
    have fresh := new.since held.since
    have apart := new.apart held.vector.taken
    have saved := saved.copied (by assumption) ((Since.grant grant).copy
      (taken_part mine (by region)) (by simpa using by region))
    have held := (held.after (Since.grant grant) (by assumption) taken (by region) (by simp)
      (by simpa using .inl ⟨low, by region⟩))
    have nonzero := grant.nonzero
    have code' := saved.code .redeemSigOpCount
    rv_run code' 194
    refine leads_branch (fun yes => absurd yes grant.nonzero) fun _ => ?_
    rv_run code' 194
    refine leads_pause (known := fun fin => Changes [(r 2 - 120#64, 12)] out fin ∧
      readLE fin (r 2 - 120#64) 8 = d) ⟨by region, by rv_fact⟩ ?_
    rintro fin ⟨stores, ptr⟩
    have size : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length + 29#64)) =
        BitVec.ofNat 64 (data.length + 29) := by
      rw [show BitVec.ofNat 64 data.length + 29#64 = BitVec.ofNat 64 (data.length + 29) from
        (BitVec.ofNat_add ..).symm]
      exact sext_word (by omega)
    rw [size, toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
    have part : Part (r 2 - 120#64, 12) (r 2 - 4368#64, 4368) := by region
    have same := changes_frozen (p := p) stores (by simpa using by region)
    have saved := saved.copied same (changes_copy stores (by simpa using by region))
    have step := Since.changes (H := H) stores (by simpa using taken_part mine part)
    have held := held.after step same taken (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    refine reached ⟨d, by rv_fact, ?_⟩
    constructor
    case saved => exact saved
    case held => exact { held with since := held.since.less (by have := units_le pos; omega) }
    case own =>
      exact ⟨⟨Nat.mod_one _, ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
        ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩
    case wrap => exact grant.fits
    case place =>
      exact .inr ⟨by omega, grant.nonzero, ptr, step.blocks _ _ pos grant.nonzero grant.live (by
        simp), fresh, apart⟩
    case u18 =>
      rw [ite_eq_right no]
      rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem redeemByte {i n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (ready : CopyReady p d b n i u) (off : Apart (d, n) (b, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 206#64, u, heap⟩
      (CopyRound d b (coreRV64RedeemSigOpCountBase + 206#64)
        (coreRV64RedeemSigOpCountBase + 222#64) n i u heap) := by
  obtain ⟨from_, to_, u14, u15, u12⟩ := ready
  have code' := code .redeemSigOpCount
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (b + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 206 222
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only [copyKept]; rv_keeps⟩
  by_cases last : d + BitVec.ofNat 64 n = d + BitVec.ofNat 64 (i + 1)
  · rw [ite_eq_left last, ite_eq_left last.symm]
    rfl
  · rw [ite_eq_right last, ite_eq_right (Ne.symm last)]
    rfl

set_option maxRecDepth 65536 in
/-- The copy of the last push. -/
theorem redeemCopy (site : RedeemSite p H r lock sig m) (short : data.length ≤ sig.length)
    (u15 : u 15 = d) (at_ : RedeemPlace p lib H cell r m spent data b c d u heap) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 194#64, u, heap⟩
      (Reached (coreRV64RedeemSigOpCountBase + 222#64) fun q out =>
        RedeemPlace p lib H cell r m spent data b c d q out ∧
          TempScript p H (r 2 - 120#64) data d out) := by
  obtain ⟨u2, u8, u9, u10, u18, u19, u22, kept, saved, held, own, wrap, place⟩ := at_
  have taken := site.taken
  have stack := site.stack
  have small := site.small
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le (short.trans small)
  have code' := saved.code .redeemSigOpCount
  rv_run code' 206 222
  refine leads_pause (known := fun mid => Changes [(r 2 - 92#64, 4)] heap mid ∧
    readLE mid (r 2 - 92#64) 4 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length
      else data.length + 29)) ⟨by region, ?_⟩ ?_
  · have fit : (if data.length ≤ 28 then data.length else data.length + 29) < 2 ^ 32 := by
      split <;> omega
    generalize (if data.length ≤ 28 then data.length else data.length + 29) = n at fit
    rv_fact
    simp only [BitVec.ushiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rintro mid ⟨stores, size⟩
  have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
  have part : Part (r 2 - 92#64, 4) (r 2 - 4368#64, 4368) := by region
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using taken_part mine part)
  have saved := saved.copied same (changes_copy stores (by simpa using by region))
  have held := held.after step same taken (by region) (by simp)
    (by simpa using .inl ⟨part, by region⟩)
  have ptr := step.copy (a := r 2 - 120#64) (n := 8) (taken_part mine (by region))
    (by simpa using by region)
  have place : (data.length ≤ 28 ∧ d = r 2 - 120#64) ∨ 28 < data.length ∧
      d ≠ 0#64 ∧ readLE mid (r 2 - 120#64) 8 = d ∧ H.block mid d data.length ∧
        Unused H m (d, data.length) ∧ Apart (d, data.length) (b, c) := by
    refine place.imp id fun ⟨long, valid, at_, live, fresh, apart⟩ => ⟨long, valid, by rv_fact, ?_,
      fresh, apart⟩
    exact step.blocks _ _ (by omega) valid live (by simp)
  clear stores step ptr same
  -- The place is apart from the frame and from the vector.
  have off {x : Word} {k : Nat} (inside : Part (x, k) (r 2 - 4368#64, 4368))
      (gap : Apart (r 2 - 120#64, 28) (x, k)) : Apart (d, data.length) (x, k) := by
    rcases place with ⟨le, rfl⟩ | ⟨_, _, _, _, fresh, _⟩
    · exact (gap.symm.mono_right (.head le)).symm
    · exact (fresh.apart (a := r 2 - 4368#64) (n := 4368) taken).mono_right inside
  have offBlock : Apart (d, data.length) (b, c) := by
    rcases place with ⟨le, rfl⟩ | ⟨_, _, _, _, _, gap⟩
    · refine ((held.away taken).mono_right ?_).symm
      exact (Part.head le).trans (by region)
    · exact gap
  have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
  have used : H.Owned mid d data.length := by
    rcases place with ⟨le, rfl⟩ | ⟨_, _, _, live, _⟩
    · exact taken_part mine ((Part.head le).trans (by region))
    · exact Heap.block_owned live
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, data.length)] mid out)
      (same : Spells d data out) (q2 : q 2 = r 2 - 160#64) (q8 : q 8 = u 8) (q9 : q 9 = u 9)
      (q10 : q 10 = u 10) (q18 : q 18 = u 18) (q19 : q 19 = u 19) (q22 : q 22 = u 22)
      (rest : Keeps [3, 4, 24, 25, 26, 27] q r) :
      RedeemPlace p lib H cell r m spent data b c d q out ∧
        TempScript p H (r 2 - 120#64) data d out := by
    have still := changes_frozen (p := p) stores (by simpa using own.write)
    have step := Since.changes (H := H) stores (by simpa using used)
    have saved := saved.copied still (changes_copy stores (by
      simpa using off (by region) (by region)))
    have size : readLE out (r 2 - 92#64) 4 = readLE mid (r 2 - 92#64) 4 := by
      have := changes_copy stores (a := r 2 - 92#64) (n := 4)
        (by simpa using off (by region) (by region))
      rv_fact
    have ptr (long : 28 < data.length) : Copy mid out (r 2 - 120#64) (r 2 - 120#64) 8 := by
      rcases place with ⟨le, _⟩ | ⟨_, _, _, _, fresh, _⟩
      · omega
      · exact changes_copy stores (by
          simpa using (fresh.apart (a := r 2 - 4368#64) (n := 4368) taken).mono_right (by region))
    have held := held.after step still taken (by region) (by simp) (by
      rw [List.forall_mem_singleton]
      rcases place with ⟨le, rfl⟩ | ⟨_, _, _, _, fresh, gap⟩
      · exact .inl ⟨(Part.head le).trans (by region), off (by region) (by region)⟩
      · exact .inr ⟨fresh, gap⟩)
    have place : (data.length ≤ 28 ∧ d = r 2 - 120#64) ∨ 28 < data.length ∧
        d ≠ 0#64 ∧ readLE out (r 2 - 120#64) 8 = d ∧ H.block out d data.length ∧
          Unused H m (d, data.length) ∧ Apart (d, data.length) (b, c) := by
      refine place.imp id fun ⟨long, valid, at_, live, fresh, apart⟩ => ⟨long, valid, ?_, ?_,
        fresh, apart⟩
      · have := ptr long
        rv_fact
      · exact step.blocks _ _ (by omega) valid live (by simp)
    refine ⟨?_, ?_, ?_, wrap, same⟩
    · constructor
      case saved => exact saved
      case held => exact held
      case own => exact own
      case wrap => exact wrap
      case place => exact place
      all_goals rv_fact
    · rv_fact
    · exact place.imp id fun ⟨long, _, at_, live, _⟩ => ⟨long, at_, own, live⟩
  by_cases empty : data = []
  · subst empty
    rw [ite_eq_left (by simp)]
    exact reached (finish _ _ .refl (fun i lt => absurd lt (Nat.not_lt_zero i)) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  have pos : 0 < data.length := List.length_pos_iff.mpr empty
  rw [ite_eq_right (ends_apart pos (by omega))]
  have contents := held.vector.same
  have source : Shown p.readable 1 (b, data.length) := by
    have := shown_slice held.vector.own.toShown (o := 0) (k := data.length)
      (by have := held.vector.fit; omega)
    rwa [BitVec.add_zero] at this
  refine (leads_copyBytes pos (fun i w now lt still ready => redeemByte (saved.code.frozen still)
    ready (offBlock.mono_right (.head held.vector.fit)) lt) source contents
    (offBlock.mono_right (.head held.vector.fit)) own wrap (by rv_fact) (by rv_fact)
    (by rv_fact)).mono ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  refine ⟨rfl, finish q out stores same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try (refine (all _ (by decide)).trans ?_; rv_fact)
  refine fun k mem => (all k (by revert k; decide)).trans ?_
  revert k mem
  change Keeps [3, 4, 24, 25, 26, 27] _ r
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
