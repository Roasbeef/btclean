import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState
import BtcLean.Impl.ISA.X86.Chain.MallocCalls

/-!
# The checks of the height and of the coinbase flag, and the end of the popped coin

The scripts are equal. `DisconnectBlock` compares the height and the coinbase flag of the
popped coin with those of the transaction, and frees the block of the script of the coin.

Checked claims:

* `leads_checked`: the coin passes, and its block is returned.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given Since TempCoin changes_frozen coinBlock coinCode fixed_copy
  mem_block taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs t b d index : Word}
  {r u : Nat → Word} {f : Flags} {coin : Coin} {height : Nat} {cb : Bool} {m : Memory}
  {post : State → Prop}

/-- The lowest bit of a number of four bytes is that of its first byte. -/
private theorem low_bit (m : Memory) (a : Word) : BitVec.setWidth 8 (BitVec.setWidth 64
    (BitVec.setWidth 32 (readLE m a 1) &&& 1#32)) =
    BitVec.setWidth 8 (readLE m a 4 &&& 1#64) := by
  simp only [readLE]
  bv_decide

set_option maxRecDepth 65536 in
/-- The popped coin passes the checks, and the block of its script is returned. -/
theorem leads_checked (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (taken : H.Owned m (r 4 - 66072#64) 66080)
    (u1 : u 1 = readLE m (r 4 - 84#64) 4) (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64)
    (u12 : u 12 = t) (u15 : u 15 = if cb then 1#64 else 0#64) (df : Forward u)
    (header : Given (user p) 8 (t + 24#64, 8)) (begin : readLE m (t + 24#64) 8 = b)
    (indexAt : readLE m (r 4 - 432#64) 8 = index)
    (heightShown : Shown (reads p) 4 (index + 24#64, 4))
    (heightAt : readLE m (index + 24#64) 4 = BitVec.ofNat 64 height)
    (popped : TempCoin (user p) H (r 4 - 120#64) coin d m)
    (origin : coin.provenance = ⟨height, cb⟩)
    (bounded : coin.output.scriptPubKey.code.val.length < 2 ^ 31)
    (next : ∀ v g mid, Keeps [4, 5, 12, 13, 14, 15] v u → v 2 = b → Forward v →
      Since H (coinBlock d coin) [calleeStack r] 0 m mid → Frozen (user p) m mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 408#64, v, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1803#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  have shownHeader : Shown (reads p) 8 (t + 24#64, 8) := header.shown
  have original : (fun _ : Unit => Linked p CoreDisconnectAMD64.image m) () := code
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have disconnect := stack
  unfold disconnectStack at stack
  have stored : readLE m (r 4 - 80#64) 4 = BitVec.ofNat 64 (2 * height + cb.toNat) := by
    have code := popped.origin
    unfold coinCode at code
    rw [origin] at code
    refine Eq.trans ?_ code
    exact congrArg (readLE m · 4) (by bv_omega)
  have small : 2 * height + cb.toNat < 2 ^ 32 := by
    have high := popped.high
    rw [origin] at high
    have := cb.toNat_le
    change height < 2 ^ 31 at high
    omega
  have shifted : BitVec.setWidth 32 (BitVec.ofNat 64 height) =
      BitVec.setWidth 32 (BitVec.ofNat 64 (2 * height + cb.toNat)) >>> 1 := by
    have := cb.toNat_le
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  x_run code'
  rw [ite_eq_left shifted]
  x_run code'
  have flag : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (readLE m (r 4 + 18446744073709551536#64) 1) &&& 1#32)) =
      BitVec.setWidth 8 (if cb = true then 1#64 else 0#64) := by
    rw [low_bit, show r 4 + 18446744073709551536#64 = r 4 - 80#64 by bv_omega, stored]
    have one : BitVec.ofNat 64 (2 * height + cb.toNat) &&& 1#64 =
        if cb = true then 1#64 else 0#64 := by
      have := cb.toNat_le
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      cases cb <;> simp
    rw [one]
  rw [ite_eq_left flag]
  x_run code'
  have size : readLE m (r 4 - 84#64) 4 = BitVec.ofNat 64
      (if coin.output.scriptPubKey.code.val.length ≤ 28 then
        coin.output.scriptPubKey.code.val.length
      else coin.output.scriptPubKey.code.val.length + 29) := by
    rw [← popped.script.size]
    exact congrArg (readLE m · 4) (by bv_omega)
  have narrow (k : Nat) (fit : k < 2 ^ 32) :
      (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have field : r 4 + 18446744073709551532#64 = r 4 - 84#64 := by bv_omega
  rw [field, size]
  rcases popped.script.place with ⟨short, -⟩ | ⟨long, ptr, own, live⟩
  · rw [ite_eq_left short, narrow _ (by omega), ite_eq_right (by omega : ¬28 <
      coin.output.scriptPubKey.code.val.length)]
    x_run code' 408
    have none : coinBlock d coin = [] := ite_eq_left short
    refine next _ _ _ (fun j mem => ?_) (by x_fact) (by x_fact) (by rw [none]; exact Since.refl)
      Frozen.refl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
  · have small29 : coin.output.scriptPubKey.code.val.length + 29 < 2 ^ 32 := by omega
    rw [ite_eq_right (by omega : ¬coin.output.scriptPubKey.code.val.length ≤ 28),
      narrow _ small29, ite_eq_left (by omega : 28 < coin.output.scriptPubKey.code.val.length + 29)]
    x_run code'
    have canon : Canonical (367856#64) := by unfold Canonical; decide
    refine leads_pause (known := fun mid => Changes [(r 4 - 464#64, 8)] m mid ∧
      readLE mid (r 4 - 464#64) 8 = 4158865#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have part : Part (r 4 - 464#64, 8) (r 4 - 66072#64, 66080) := by region
    have same := changes_frozen (p := user p) stores (by simpa using by region)
    have first := Since.changes (H := H) stores (by simpa using taken_part taken part)
    have held : H.block mid d coin.output.scriptPubKey.code.val.length :=
      first.blocks _ _ (by omega) (popped.valid _ (mem_block.mpr ⟨long, rfl⟩)) live (by simp)
    have low : r 4 + 18446744073709551152#64 = r 4 - 464#64 := by bv_omega
    have under : r 4 - 464#64 - 4104#64 = r 4 - 4568#64 := by rw [BitVec.sub_sub]; rfl
    have under' : r 4 - 464#64 - 4096#64 = r 4 - 4560#64 := by rw [BitVec.sub_sub]; rfl
    refine leads_handed (leads_free (n := coin.output.scriptPubKey.code.val.length) cover
      ?link ?df ?stack ?top ?block) keep ?_
    case link => simp only [↓readPut]; rw [low, ret]; x_side
    case df => x_fact
    case stack => simp only [↓readPut]; rw [low, under]; region
    case top => simp only [↓readPut]; rw [low]; region
    case block => simpa only [↓readPut] using held
    intro q g after q4 kept df' _ released frozen
    simp only [↓readPut] at q4 kept released
    rw [low] at q4 released
    rw [under'] at released
    have freed := Since.release released
    have before : Since H [] [calleeStack r] 0 m mid :=
      first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by unfold calleeStack; region⟩)
    have all := before.before freed (List.forall_mem_singleton.mpr
      ⟨_, .head _, by unfold calleeStack; region⟩)
    have q5 : q 5 = u 5 := by x_fact
    have q12 : q 12 = u 12 := by x_fact
    have q13 : q 13 = u 13 := by x_fact
    have q14 : q 14 = u 14 := by x_fact
    have q15 : q 15 = u 15 := by x_fact
    have q4' : q 4 = u 4 := by rw [q4, u4]; bv_omega
    have kept8 : Copy m after (t + 24#64) (t + 24#64) 8 :=
      fixed_copy (p := user p) (same.trans frozen) header.fixed
    have code' := (Linked.frozen original (same.trans frozen)) .disconnectBlock
    simp only [↓readPut]
    rw [low, ret]
    have again : readLE after (t + 24#64) 8 = b := (read_copied kept8).trans begin
    x_run code' 408
    have block : coinBlock d coin = [(d, coin.output.scriptPubKey.code.val.length)] :=
      ite_eq_right (by omega)
    refine next _ _ _ (fun j mem => ?_) (by x_fact) (by x_fact) (by rw [block]; exact all)
      (same.trans frozen)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
