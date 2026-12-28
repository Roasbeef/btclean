import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveCoin

/-!
# `ApplyTxInUndo` on x86-64

`ApplyTxInUndo` gives a spent coin back to the view. It asks `HaveCoin` first, because a coin
that is there is replaced and makes the result unclean. Then it moves the coin of the undo data
into the view with `AddCoin`.

The undo data of a block that this code has connected has the height of each coin, and a height
is not zero. So the search for the height of another coin of the transaction is not reached.

Checked claims:

* `leads_applyUndo`: the coin is in the view afterwards, and the result tells whether a coin was
  there before.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinLeft OutPointAt Since Spread TempCoin Through changes_frozen
  coinBlock coinCode fixed_copy putCoin taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs : Word} {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {coin : Coin} {d : Word} {m m₀ : Memory}

/-- A call of `ApplyTxInUndo`. The coin of the undo data is at RDI, the view at RSI and the
outpoint at RDX. The function uses 65608 bytes of stack. -/
structure UndoSite (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (coin : Coin) (d : Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 65608#64, 65608)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 65608#64) 65616
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - 65608#64, 65616)
  /-- The view. -/
  view : V.holds (r 6) coins F m
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 2) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (writes p) (r 2, 36) ∨ H.Owned m (r 2) 36 ∧
    ∀ q ∈ F ++ [(r 4 - 65608#64, 65616), (r 7, 48)], Apart q (r 2, 36)
  /-- The coin of the undo data. -/
  object : TempCoin (user p) H (r 7) coin d m
  /-- The object is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 4 - 65608#64, 65616)], Apart q (r 7, 48)
  /-- So is the block of the script, which is also apart from the object. -/
  block : ∀ b ∈ coinBlock d coin, ∀ q ∈ F ++ [(r 4 - 65608#64, 65616), (r 7, 48)], Apart q b
  /-- The size of the script fits a signed number of 32 bits. -/
  small : coin.output.scriptPubKey.code.val.length + 29 < 2 ^ 31
  /-- The undo data knows the height of the coin. -/
  height : coin.provenance.height ≠ 0
  /-- There is room for the coins of `HaveCoin` and `AddCoin`. -/
  room : ∃ k, V.room (r 6) m (k + V.cost + V.cost)

/-- The result of `ApplyTxInUndo`: the view stands for the set with the coin. EAX is 1 if a
coin was there before, and 0 if not. -/
def UndoBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (coin : Coin) (d : Word) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64ApplyTxInUndoBase, r, f, m, fs⟩
    (F ++ coinBlock d coin ++ [(r 4 - 65608#64, 65608), (r 7, 48)]) fun q heap =>
    (q 0).setWidth 32 = (if (coins.lookup o).isSome then 1#32 else 0#32) ∧
    Through H (V.room (r 6)) (F ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] (V.cost + V.cost) m heap ∧
      ∃ F', Spread H m (F ++ coinBlock d coin) F' ∧ V.holds (r 6) (putCoin coins o coin) F' heap ∧
        CoinLeft H (r 7) coin d F' heap

set_option maxRecDepth 65536 in
/-- `ApplyTxInUndo` gives the coin back when `FetchCoin` and `AddCoin` work. -/
theorem leads_applyUndo (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : UndoSite V r coins F o coin d m) :
    Leads p lib ⟨coreAMD64ApplyTxInUndoBase, r, f, m, fs⟩
      (UndoBack V r f fs coins F o coin d m) := by
  have link := site.link
  have df := site.df
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen later) .applyTxInUndo
  x_run code' 40
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 64)] m mid ∧
    readLE mid (r 4 - 8#64) 8 = r 13 ∧ readLE mid (r 4 - 16#64) 8 = r 12 ∧
    readLE mid (r 4 - 24#64) 8 = r 5 ∧ readLE mid (r 4 - 32#64) 8 = r 3 ∧
    readLE mid (r 4 - 48#64) 8 = readLE mid (fs + 40#64) 8)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, s13, s12, s5, s3, sg⟩
  obtain ⟨k0, room⟩ := site.room
  have outer : CoinSite V 65608 (fun i => if i = 7 then r 6 else if i = 6 then r 2 else r i)
      coins F o m := {
    link := link
    df := df
    stack := stack
    top := top
    taken := site.taken
    off := site.off
    view := site.view
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => both.2 q (by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (by rw [List.mem_singleton.mp mem]; exact .head _))⟩
    room := ⟨k0 + V.cost, room⟩ }
  have same := changes_frozen (p := user p) stores (by simpa using by region)
  have inner : Part (r 4 - 64#64, 64) (r 4 - 65608#64, 65616) := by region
  have first := Since.changes (H := H) stores (by simpa using taken_part site.taken inner)
  have viewed : V.holds (r 6) coins F mid :=
    V.after site.view first same (by simp) (by
      simpa using fun a n mem => ((site.off (a, n) mem).mono_right inner).symm)
  obtain ⟨t, tableShown, table, slotShown, slot⟩ := V.virtual viewed
  replace tableShown : Shown (reads p) 8 (r 6, 8) := tableShown
  replace slotShown : Shown (reads p) 8 (t + 8#64, 8) := slotShown
  have code' := (code.frozen (later.trans same)) .applyTxInUndo
  have canon : Canonical coreAMD64HaveCoinBase := by unfold Canonical; decide
  x_run code'
  refine leads_pause (known := fun heap => Changes [(r 4 - 64#64, 64)] m heap ∧
    readLE heap (r 4 - 64#64) 8 = 4125041#64 ∧
    readLE heap (r 4 - 8#64) 8 = r 13 ∧ readLE heap (r 4 - 16#64) 8 = r 12 ∧
    readLE heap (r 4 - 24#64) 8 = r 5 ∧ readLE heap (r 4 - 32#64) 8 = r 3 ∧
    readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro h2 ⟨stored, ret, k13, k12, k5, k3, kg⟩
  have same2 := changes_frozen (p := user p) stored (by simpa using by region)
  have pushed := Since.changes (H := H) stored (by simpa using taken_part site.taken inner)
  have low : r 4 + 18446744073709551552#64 = r 4 - 64#64 := by bv_omega
  have under : r 4 - 64#64 - 65544#64 = r 4 - 65608#64 := by rw [BitVec.sub_sub]; rfl
  refine leads_handed (leads_haveCoin host coinsCode fetch (later.trans same2)
    (outer.next (k := 65544) stored same2 (by simpa using inner) ?link ?df ?top ?low ?stack
      ?w7 ?w6)) keep ?_
  case link => simp only [↓readPut]; rw [low, ret]; x_side
  case df => x_fact
  case top => simp only [↓readPut]; rw [low]; region
  case low =>
    simp only [↓readPut]
    rw [low, under]
    exact (by region : Part (r 4 - 65608#64, 65552) (r 4 - 65608#64, 65616))
  case stack => simp only [↓readPut]; rw [low, under]; region
  case w7 => simp only [↓readPut, ↓reduceIte]
  case w6 => simp only [↓readPut, ↓reduceIte, (by decide : (6 : Nat) ≠ 7)]
  intro q g heap q4 kept df still out after
  simp only [↓readPut] at q4 kept still out
  rw [low, under] at still out
  rw [low] at q4
  obtain ⟨step, F', grown, view', found⟩ := out
  have mine := pushed.owned site.taken
  have off2 : ∀ f ∈ F, Apart f (r 4 - 65608#64, 65616) := site.off
  have object2 := site.object.after pushed
    (List.forall_mem_singleton.mpr ((site.apart _ (List.mem_append_right _ (.head _))).mono
      inner))
    fun b mem => List.forall_mem_singleton.mpr
      ((site.block b mem _ (List.mem_append_right _ (.head _))).mono inner)
  have object3 : TempCoin (user p) H (r 7) coin d heap := object2.through step
    (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (site.apart _ (List.mem_append_right _ (.head _))).mono (by region))
    fun b here q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.block b here q (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (site.block b here _ (List.mem_append_right _ (.head _))).mono (by region)
  have high : Part (r 4 - 56#64, 64) (r 4 - 65608#64, 65616) := by region
  have frame : Copy h2 heap (r 4 - 56#64) (r 4 - 56#64) 64 :=
    step.copy (taken_part mine high) fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (off2 q mem).mono_right high
      · rw [List.mem_singleton.mp mem]
        region
  have q13 : q 13 = r 6 := by x_fact
  have q12 : q 12 = r 7 := by x_fact
  have q5 : q 5 = r 2 := by x_fact
  have q3 : q 3 = r 3 := by x_fact
  have q4' : q 4 = r 4 - 56#64 := by rw [q4]; bv_omega
  have code2 := object3.origin
  have object4 : Shown (reads p) 8 (r 7, 48) := object3.object.toShown
  have code' := (code.frozen (later.trans (same2.trans after))) .applyTxInUndo
  simp only [↓readPut]
  rw [low, ret]
  x_run code'
  have known : (BitVec.setWidth 32 (BitVec.ofNat 64 (coinCode coin.provenance))).toNat =
      coinCode coin.provenance := by
    have := site.object.high
    have := coin.provenance.coinbase.toNat_le
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold coinCode
    omega
  have above : ¬(BitVec.setWidth 32 (BitVec.ofNat 64 (coinCode coin.provenance))).toNat ≤ 1 := by
    rw [known]
    unfold coinCode
    have := site.height
    omega
  rw [ite_eq_right above]
  x_run code'
  have flag : BitVec.setWidth 64 (BitVec.setWidth 8
      (if (coins.lookup o).isSome = true then 1#64 else 0#64)) =
      if (coins.lookup o).isSome = true then 1#64 else 0#64 := by
    split <;> rfl
  rw [flag]
  refine leads_pause (known := fun next => Changes [(r 4 - 64#64, 8)] heap next ∧
    readLE next (r 4 - 64#64) 8 = 4125068#64) ⟨by region, by x_fact⟩ ?_
  rintro h3 ⟨stored3, ret3⟩
  have small8 : Part (r 4 - 64#64, 8) (r 4 - 65608#64, 65616) := by region
  have same3 := changes_frozen (p := user p) stored3 (by simpa using by region)
  have roomh2 : V.room (r 6) h2 (k0 + V.cost + V.cost) :=
    V.room_after site.view pushed same2 (by simp)
      (by simpa using fun a n mem => ((off2 (a, n) mem).mono_right inner).symm) _ room
  have roomh : V.room (r 6) heap (k0 + V.cost) := step.room _ roomh2
  have offF : ∀ f ∈ F', Apart f (r 4 - 65608#64, 65616) := grown.apart mine off2
  have mine' : H.Owned heap (r 4 - 65608#64) 65616 := step.owned mine off2
  have pushed3 := Since.changes (H := H) stored3 (by simpa using taken_part mine' small8)
  have point3 : OutPointAt (user p) (r 2) o heap ∧ (Fixed (writes p) (r 2, 36) ∨
      H.Owned heap (r 2) 36 ∧ ∀ q ∈ F' ++ [(r 4 - 65608#64, 65616)], Apart q (r 2, 36)) := by
    rcases site.still with fixed | ⟨own, apart⟩
    · exact ⟨site.point.copied (fixed_copy (p := user p) (same2.trans after) fixed), .inl fixed⟩
    · have offs : ∀ f ∈ F, Apart f (r 2, 36) := fun f mem =>
        apart f (List.mem_append_left _ mem)
      have offStack : Apart (r 4 - 65608#64, 65616) (r 2, 36) :=
        apart _ (List.mem_append_right _ (.head _))
      have own2 := pushed.owned own
      have one : Copy m h2 (r 2) (r 2) 36 :=
        pushed.copy own (List.forall_mem_singleton.mpr (offStack.mono inner))
      have two : Copy h2 heap (r 2) (r 2) 36 := step.copy own2 fun q mem => by
        rcases List.mem_append.mp mem with mem | mem
        · exact offs q mem
        · rw [List.mem_singleton.mp mem]
          exact offStack.mono (by region)
      exact ⟨(site.point.copied one).copied two, .inr ⟨step.owned own2 offs,
        List.forall_mem_append.mpr ⟨grown.apart own2 offs,
          List.forall_mem_singleton.mpr offStack⟩⟩⟩
  have last : readLE heap (r 4) 8 = readLE m (r 4) 8 := by x_fact
  have outer3 : CoinSite V 65608 (fun i => if i = 7 then r 6 else if i = 6 then r 2 else r i)
      coins F' o heap := {
    link := by
      change Canonical (readLE heap (r 4) 8)
      rw [last]
      exact link
    df := outer.df
    stack := stack
    top := top
    taken := mine'
    off := offF
    view := view'
    point := point3.1
    still := point3.2
    room := ⟨k0, roomh⟩ }
  have block2 : ∀ b ∈ coinBlock d coin, H.Owned heap b.1 b.2 := object3.block_taken
  have blockh2 : ∀ b ∈ coinBlock d coin, H.Owned h2 b.1 b.2 := object2.block_taken
  have blockF : ∀ b ∈ coinBlock d coin, ∀ q ∈ F', Apart q b := fun b here =>
    grown.apart (blockh2 b here) fun f mem => site.block b here f (List.mem_append_left _ mem)
  have blockStack : ∀ b ∈ coinBlock d coin, Apart (r 4 - 65608#64, 65616) b := fun b here =>
    site.block b here _ (List.mem_append_right _ (.head _))
  have offObject : Apart (r 4 - 65608#64, 65616) (r 7, 48) :=
    site.apart _ (List.mem_append_right _ (.head _))
  have object5 : TempCoin (user p) H (r 7) coin d h3 := object3.after pushed3
    (List.forall_mem_singleton.mpr (offObject.mono small8))
    fun b here => List.forall_mem_singleton.mpr ((blockStack b here).mono small8)
  have objectF : ∀ f ∈ F, Apart f (r 7, 48) := fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  have objectF' : ∀ f ∈ F', Apart f (r 7, 48) :=
    grown.apart (pushed.owned site.object.taken) objectF
  have under3 : r 4 - 64#64 - 4504#64 = r 4 - 4568#64 := by rw [BitVec.sub_sub]; rfl
  have callee : Part (r 4 - 4568#64, 4512) (r 4 - 65608#64, 65616) := by region
  refine leads_handed (add (later.trans (same2.trans (after.trans same3)))
    (o := o) (coin := coin) (d := d) (coins := coins) (F := F')
    { toCoinSite := outer3.next (k := 4504) stored3 same3 (by simpa using small8) ?link ?df ?top
        ?low ?stack ?w7 ?w6
      object := ?object
      apart := ?apart
      block := ?block
      small := site.small
      fresh := ?fresh }) keep ?_
  case link => simp only [↓readPut]; rw [low, ret3]; x_side
  case df => x_fact
  case top => simp only [↓readPut]; rw [low]; region
  case low =>
    simp only [↓readPut]
    rw [low, under3]
    exact (by region : Part (r 4 - 4568#64, 4512) (r 4 - 65608#64, 65616))
  case stack => simp only [↓readPut]; rw [low, under3]; region
  case w7 => simp only [↓readPut, ↓reduceIte]
  case w6 => simp only [↓readPut, ↓reduceIte, (by decide : (6 : Nat) ≠ 7)]
  case object => simpa only [↓readPut] using object5
  case apart =>
    simp only [↓readPut]
    rw [low, under3]
    exact List.forall_mem_append.mpr
      ⟨objectF', List.forall_mem_singleton.mpr (offObject.mono callee)⟩
  case block =>
    simp only [↓readPut]
    rw [low, under3]
    exact fun b here => List.forall_mem_append.mpr ⟨blockF b here, List.forall_mem_cons.mpr
      ⟨(blockStack b here).mono callee, List.forall_mem_singleton.mpr
        (site.block b here _ (List.mem_append_right _ (.tail _ (.head _))))⟩⟩
  case fresh =>
    intro _
    simp only [↓readPut]
    cases found : coins.lookup o with
    | none => exact .inr rfl
    | some c => exact .inl (show (1#64).setWidth 8 ≠ 0#8 by decide)
  intro q2 g2 last2 top2 kept2 df2 still2 out2 after2
  simp only [↓readPut] at top2 kept2 still2 out2
  rw [low, under3] at still2 out2
  rw [low] at top2
  obtain ⟨step2, F'', grown2, view2, left⟩ := out2
  have high3 := pushed3.owned (taken_part mine' high)
  have frame3 : Copy heap h3 (r 4 - 56#64) (r 4 - 56#64) 64 :=
    pushed3.copy (taken_part mine' high) (by simpa using by region)
  have frame4 : Copy h3 last2 (r 4 - 56#64) (r 4 - 56#64) 64 :=
    step2.copy high3 fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact (offF q mem).mono_right high
        · exact ((blockStack q mem).symm).mono_right high
      · rcases List.mem_cons.mp mem with rfl | mem
        · region
        · rw [List.mem_singleton.mp mem]
          exact (offObject.symm).mono_right high
  have frozen : Frozen (user p) m last2 := same2.trans (after.trans (same3.trans after2))
  have saved13 : readLE last2 (r 4 - 8#64) 8 = r 13 := by x_fact
  have saved12 : readLE last2 (r 4 - 16#64) 8 = r 12 := by x_fact
  have saved5 : readLE last2 (r 4 - 24#64) 8 = r 5 := by x_fact
  have saved3 : readLE last2 (r 4 - 32#64) 8 = r 3 := by x_fact
  have gg : readLE m (fs + 40#64) 8 = readLE last2 (fs + 40#64) 8 :=
    (Symbolic.read_copied (fixed_copy (p := user p) frozen guardFixed)).symm
  have sg2 : readLE last2 (r 4 - 48#64) 8 = readLE last2 (fs + 40#64) 8 := by
    rw [← gg]
    x_fact
  have link2 : readLE last2 (r 4) 8 = readLE m (r 4) 8 := by x_fact
  have q23 : q2 3 = if (coins.lookup o).isSome = true then 1#64 else 0#64 := by x_fact
  have q24 : q2 4 = r 4 - 56#64 := by rw [top2]; bv_omega
  have q214 : q2 14 = r 14 := by x_fact
  have q215 : q2 15 = r 15 := by x_fact
  have code' := (code.frozen (later.trans frozen)) .applyTxInUndo
  simp only [↓readPut]
  rw [low, ret3]
  x_run code'
  x_run code'
  have answer : (BitVec.setWidth 64 (BitVec.setWidth 32
      (if (coins.lookup o).isSome = true then 1#64 else 0#64))).setWidth 32 =
      if (coins.lookup o).isSome = true then 1#32 else 0#32 := by
    split <;> rfl
  have rooms : ∀ a n, (a, n) ∈ F → Apart (a, n) (r 4 - 65608#64, 65616) := fun a n mem =>
    off2 (a, n) mem
  have wide : Part (r 4 - 65608#64, 65608) (r 4 - 65608#64, 65616) := by region
  have inside : ∀ q ∈ [(r 4 - 4568#64, 4504), (r 7, 48)],
      ∃ g ∈ [(r 4 - 65608#64, 65608), (r 7, 48)], Part q g := by
    exact List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩
  have one : Through H (V.room (r 6)) (F ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] 0 m h2 :=
    (pushed.beside (F := F ++ coinBlock d coin) (R := V.room (r 6)) fun k here =>
      V.room_after site.view pushed same2 (by simp)
        (by simpa using fun a n mem => ((off2 (a, n) mem).mono_right inner).symm) k here).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have two : Through H (V.room (r 6)) (F ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] V.cost h2 heap :=
    step.view (fun f mem => ⟨f, List.mem_append_left _ mem, .refl⟩)
      (List.forall_mem_singleton.mpr
        ⟨_, List.mem_append_right _ (.head _), by region⟩)
  have three : Through H (V.room (r 6)) (F' ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] 0 heap h3 :=
    (pushed3.beside (F := F' ++ coinBlock d coin) (R := V.room (r 6)) fun k here =>
      V.room_after view' pushed3 same3 (by simp)
        (by simpa using fun a n mem => ((offF (a, n) mem).mono_right small8).symm) k here).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have four : Through H (V.room (r 6)) (F' ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] V.cost h3 last2 := step2.parts inside
  have grownB : Spread H h2 (F ++ coinBlock d coin) (F' ++ coinBlock d coin) := fun x own out => by
    rw [outside_iff] at out ⊢
    intro q mem
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (grown x own (outside_iff.mpr fun g at_ =>
        out g (List.mem_append_left _ at_))) q mem
    · exact out q (List.mem_append_right _ mem)
  have all : Through H (V.room (r 6)) (F ++ coinBlock d coin)
      [(r 4 - 65608#64, 65608), (r 7, 48)] (V.cost + V.cost) m last2 := by
    have first := one.join two .refl fun q mem => .inl ⟨q, List.mem_append_right _ mem, .refl⟩
    have second := three.join four .refl fun q mem => .inl ⟨q, List.mem_append_right _ mem, .refl⟩
    have grownA : Spread H m (F ++ coinBlock d coin) (F' ++ coinBlock d coin) :=
      fun x own out => grownB x (one.used x own out) out
    have both := first.join second grownA fun q mem => .inl
      ⟨q, List.mem_append_right _ mem, .refl⟩
    exact both.less (fun _ => V.room_less) (by omega)
  have spread : Spread H m (F ++ coinBlock d coin) F'' := fun x own out => by
    have mid := (one.join two .refl fun q mem => .inl ⟨q, List.mem_append_right _ mem, .refl⟩)
    have own2 := mid.used x own out
    have out2 := grownB x (one.used x own out) out
    exact grown2 x (three.used x own2 out2) out2
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) all.keeps
    ⟨?_, all, F'', spread, view2, left⟩
  simp only [↓readPut]
  exact answer

end BtcLean.Impl.ISA.X86.Chain
