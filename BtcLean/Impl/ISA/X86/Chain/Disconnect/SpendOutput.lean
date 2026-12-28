import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# The call of `SpendCoin` for an output

`DisconnectBlock` builds the outpoint of the output and an empty coin in its frame, and takes
the coin of that outpoint out of the view.

Checked claims:

* `leads_spendOutput`: the coin is in the frame afterwards, and the view does not have it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutPointAt Since Spells Spread TempCoin Through changes_frozen
  coinBlock copy_more taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v t w16 w24 block index : Word} {r u : Nat → Word} {f : Flags} {cb : Bool} {o c : Nat}
  {F₀ F : List (Word × Nat)} {coins : UtxoSet} {coin : Coin} {hash : Hash256} {m₀ heap : Memory}
  {post : State → Prop}

/-- A read of four bytes is the low half of a read of eight. -/
private theorem low_four (m : Memory) (a : Word) :
    readLE m a 4 = BitVec.setWidth 64 (BitVec.setWidth 32 (readLE m a 8)) := by
  simp only [readLE]
  bv_decide

set_option maxRecDepth 65536 in
/-- `DisconnectBlock` takes the coin of the output `o` out of the view. -/
theorem leads_spendOutput (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image heap)
    (spend : SpendsCoins V lib fs m₀) (ground : Ground p H r F₀ m₀)
    (walk : Walk V r v F₀ m₀ c F coins heap) (locals : Locals r fs block index v m₀ heap)
    (state : OutState r t cb o w16 w24 hash.bytes u heap)
    (found : coins.lookup ⟨hash, UInt32.ofNat o⟩ = some coin)
    (more : ∃ k, V.room v heap (k + V.cost))
    (next : ∀ q g mid F' d, q 4 = r 4 - 456#64 → Keeps saved q u → Forward q →
      Walk V r v F₀ m₀ (c + V.cost) F' (coins.erase ⟨hash, UInt32.ofNat o⟩) mid →
      Through H (V.room v) F [calleeStack r, coinArea r] V.cost heap mid →
      Spread H heap F (F' ++ coinBlock d coin) → q 0 = 1#64 →
      TempCoin (user p) H (r 4 - 120#64) coin d mid →
      (∀ b ∈ coinBlock d coin, ∀ x ∈ F', Apart x b) →
      Copy heap mid (r 4 - 456#64) (r 4 - 456#64) 288 →
      Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 575#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 485#64, u, f, heap, fs⟩ post := by
  have code' := code .disconnectBlock
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have df := state.df
  have u4 := state.u4
  have u5 := state.u5
  have stack := ground.stack
  unfold disconnectStack at stack
  have top := ground.top
  have slot := state.slot
  have view := locals.view
  have number : BitVec.setWidth 64 (BitVec.setWidth 32 (readLE heap (r 4 + 18446744073709551216#64)
      4 >>> 0)) = BitVec.setWidth 64 (UInt32.ofNat o).toBitVec := by
    have counter : readLE heap (r 4 + 18446744073709551216#64) 8 = BitVec.ofNat 64 o :=
      (congrArg (readLE heap · 8) (by bv_omega)).trans slot
    have narrow : BitVec.setWidth 32 (BitVec.ofNat 64 o) = BitVec.ofNat 32 o :=
      BitVec.setWidth_ofNat_of_le (by decide) o
    rw [low_four, counter, narrow, BitVec.ushiftRight_zero, UInt32.toBitVec_ofNat']
    exact congrArg (BitVec.setWidth 64)
      ((BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _))
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 464#64, 8),
      (r 4 - 168#64, 48), (r 4 - 120#64, 48)] heap mid ∧
    readLE mid (r 4 - 464#64) 8 = 4158783#64 ∧
    readLE mid (r 4 - 168#64) 8 = readLE heap (r 4 - 232#64) 8 ∧
    readLE mid (r 4 - 160#64) 8 = readLE heap (r 4 - 224#64) 8 ∧
    readLE mid (r 4 - 152#64) 8 = readLE heap (r 4 - 216#64) 8 ∧
    readLE mid (r 4 - 144#64) 8 = readLE heap (r 4 - 208#64) 8 ∧
    readLE mid (r 4 - 136#64) 4 = (UInt32.ofNat o).toBitVec.setWidth 64 ∧
    readLE mid (r 4 - 84#64) 4 = 0#64)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, ?_, ?_⟩ ?_
  · x_fact
    exact number
  · x_fact
    rfl
  rintro mid ⟨stores, ret, one, two, three, four, number, empty⟩
  have mine := walk.taken ground
  have away := walk.off ground
  have parts : ∀ q ∈ [(r 4 - 464#64, 8), (r 4 - 168#64, 48), (r 4 - 120#64, 48)],
      Part q (r 4 - 66072#64, 66072) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩
  have wide : Part (r 4 - 66072#64, 66072) (r 4 - 66072#64, 66080) := by region
  have same := changes_frozen (p := user p) stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩)
  have first := Since.changes (H := H) stores fun q mem =>
    taken_part mine ((parts q mem).trans wide)
  have off : ∀ q ∈ [] ++ [(r 4 - 464#64, 8), (r 4 - 168#64, 48), (r 4 - 120#64, 48)],
      ∀ g ∈ F, Apart q g := fun q mem g inside =>
    ((away g inside).mono_right ((parts q (by simpa using mem)).trans wide)).symm
  have viewed : V.holds v coins F mid := V.after walk.view first same (by simp) off
  have roomy : ∃ k, V.room v mid (k + V.cost) := by
    obtain ⟨k, here⟩ := more
    exact ⟨k, V.room_after walk.view first same (by simp) off _ here⟩
  have copied : Copy heap mid (r 4 - 168#64) (r 4 - 232#64) 32 := by
    have step0 : Copy heap mid (r 4 - 168#64) (r 4 - 232#64) 0 := fun i lt =>
      absurd lt (Nat.not_lt_zero i)
    have at_ (a : Word) (o k : Nat) (eq : a - BitVec.ofNat 64 o + BitVec.ofNat 64 k =
        a - BitVec.ofNat 64 (o - k)) : a - BitVec.ofNat 64 o + BitVec.ofNat 64 k =
        a - BitVec.ofNat 64 (o - k) := eq
    have step1 := copy_more step0 (k := 8) (by simpa using one)
    have step2 := copy_more step1 (k := 8) (show readLE mid (r 4 - 168#64 + 8#64) 8 =
      readLE heap (r 4 - 232#64 + 8#64) 8 by
        rw [show r 4 - 168#64 + 8#64 = r 4 - 160#64 by bv_omega,
          show r 4 - 232#64 + 8#64 = r 4 - 224#64 by bv_omega]
        exact two)
    have step3 := copy_more step2 (k := 8) (show readLE mid (r 4 - 168#64 + 16#64) 8 =
      readLE heap (r 4 - 232#64 + 16#64) 8 by
        rw [show r 4 - 168#64 + 16#64 = r 4 - 152#64 by bv_omega,
          show r 4 - 232#64 + 16#64 = r 4 - 216#64 by bv_omega]
        exact three)
    exact copy_more step3 (k := 8) (show readLE mid (r 4 - 168#64 + 24#64) 8 =
      readLE heap (r 4 - 232#64 + 24#64) 8 by
        rw [show r 4 - 168#64 + 24#64 = r 4 - 144#64 by bv_omega,
          show r 4 - 232#64 + 24#64 = r 4 - 208#64 by bv_omega]
        exact four)
  have point : OutPointAt (user p) (r 4 - 168#64) ⟨hash, UInt32.ofNat o⟩ mid := by
    have shown : Shown (reads p) 4 (r 4 - 168#64, 36) := by region
    refine ⟨shown, fun i lt => ?_, ?_⟩
    · have length : hash.bytes.length = 32 := hash.length_val
      rw [copied i (by change i < hash.bytes.length at lt; omega)]
      exact state.hash i lt
    · rw [show r 4 - 168#64 + 32#64 = r 4 - 136#64 by bv_omega]
      exact number
  have held := first.owned mine
  have low : r 4 - 464#64 - 65576#64 = r 4 - 66040#64 := by rw [BitVec.sub_sub]; rfl
  have callee : Part (r 4 - 66040#64, 65584) (r 4 - 66072#64, 66072) := by region
  refine leads_spend spend (walk.same.trans same) (o := ⟨hash, UInt32.ofNat o⟩) (coin := coin)
    (coins := coins) (F := F)
    { link := ?link
      df := ?df
      stack := ?stack
      top := ?top
      taken := ?taken
      off := ?off
      view := ?view
      point := ?point
      still := ?still
      room := ?room
      found := found
      object := ?object
      objectTaken := ?objectTaken
      apart := ?apart
      empty := ?empty } keep ?_
  all_goals try simp only [↓readPut]
  all_goals try rw [show r 4 + 18446744073709551152#64 = r 4 - 464#64 by bv_omega]
  all_goals try rw [show r 4 + 18446744073709551448#64 = r 4 - 168#64 by bv_omega]
  all_goals try rw [show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega]
  case link => rw [ret]; x_side
  case df => x_fact
  case stack => rw [low]; region
  case top => region
  case taken => rw [low]; exact taken_part held (callee.trans wide)
  case off => rw [low]; exact fun g inside => (away g inside).mono_right (callee.trans wide)
  case view => exact viewed
  case point => exact point
  case still =>
    refine .inr ⟨taken_part held (by region), ?_⟩
    rw [low]
    refine List.forall_mem_append.mpr ⟨fun g inside => ?_, List.forall_mem_singleton.mpr
      (by region)⟩
    exact (away g inside).mono_right (by region)
  case room => exact roomy
  case object => region
  case objectTaken => exact taken_part held (by region)
  case apart =>
    rw [low]
    refine List.forall_mem_append.mpr ⟨fun g inside => ?_, List.forall_mem_singleton.mpr
      (by region)⟩
    exact (away g inside).mono_right (by region)
  case empty =>
    rw [show r 4 - 120#64 + 36#64 = r 4 - 84#64 by bv_omega]
    exact empty
  intro q g after F' d q4 kept df frozen result step spread view temp blocks
  rw [low] at step
  have q4' : q 4 = r 4 - 456#64 := by rw [q4]; bv_omega
  have reg3 : q 3 = u 3 := by x_fact
  have reg5 : q 5 = u 5 := by x_fact
  have reg12 : q 12 = u 12 := by x_fact
  have reg13 : q 13 = u 13 := by x_fact
  have reg14 : q 14 = u 14 := by x_fact
  have reg15 : q 15 = u 15 := by x_fact
  have regs : Keeps saved q u := by
    simp only [Keeps, saved, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨reg3, reg5, reg12, reg13, reg14, reg15⟩
  have inside : ∀ x ∈ [(r 4 - 66040#64, 65576), (r 4 - 120#64, 48)],
      ∃ y ∈ F ++ [calleeStack r, coinArea r], Part x y := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨calleeStack r, List.mem_append_right _ (.head _), by unfold calleeStack; region⟩,
      ⟨coinArea r, List.mem_append_right _ (.tail _ (.head _)), by unfold coinArea; region⟩⟩
  have before : Through H (V.room v) F [calleeStack r, coinArea r] 0 heap mid :=
    (first.beside (F := F) (R := V.room v) fun k here =>
      V.room_after walk.view first same (by simp) off k here).parts (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨calleeStack r, .head _, by unfold calleeStack; region⟩,
        ⟨coinArea r, .tail _ (.head _), by unfold coinArea; region⟩,
        ⟨coinArea r, .tail _ (.head _), by unfold coinArea; region⟩⟩)
  have both : Through H (V.room v) F [calleeStack r, coinArea r] (0 + V.cost) heap after :=
    before.join step .refl fun x mem => .inl (inside x mem)
  rw [Nat.zero_add] at both
  have grown : Spread H heap F (F' ++ coinBlock d coin) := fun x own out =>
    spread x (first.used x own (by simp [Outside])) out
  have narrowed : Spread H heap F F' := fun x own out => by
    have all := grown x own out
    rw [outside_iff] at all ⊢
    exact fun g inside => all g (List.mem_append_left _ inside)
  have walked := walk.step both narrowed view (same.trans frozen) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by unfold calleeStack disconnectStack; region,
      by unfold coinArea disconnectStack; region⟩)
  have held' : H.Owned mid (r 4 - 66072#64) 66080 := held
  have keep' : ∀ (a : Word) (n : Nat), Part (a, n) (r 4 - 66072#64, 66080) →
      Apart (r 4 - 464#64, 8) (a, n) → Apart (r 4 - 168#64, 48) (a, n) →
      Apart (r 4 - 120#64, 48) (a, n) → Apart (r 4 - 66040#64, 65576) (a, n) →
      Copy heap after a a n := by
    intro a n part one two three four
    have early : Copy heap mid a a n := first.copy (taken_part mine part) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨one, two, three⟩)
    have late : Copy mid after a a n := step.copy (taken_part held' part) fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (away x mem).mono_right part
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact four
        · rw [List.mem_singleton.mp mem]
          exact three
    exact fun i lt => (late i lt).trans (early i lt)
  rw [ret]
  exact next q g after F' d q4' regs df walked both grown result temp blocks
    (keep' _ 288 (by region) (by region) (by region) (by region) (by region))
    (keep' _ 72 (by region) (by region) (by region) (by region) (by region))

end BtcLean.Impl.ISA.X86.Chain
