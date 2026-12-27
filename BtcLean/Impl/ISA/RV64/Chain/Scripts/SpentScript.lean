import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Source
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.OneRange
import BtcLean.Impl.ISA.RV64.Chain.TempScript
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentBytes

/-!
# The copy of one spent output

`CheckInputScripts` gets the coin of an input from the view and makes a record from its output. A
script of up to 28 bytes goes into the record. A longer script gets a block from `malloc`. A short
script that the coin keeps in a block goes into the record too.

Checked claims:

* `leads_spentScript`: the record has the amount of the coin and a copy of its script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {u : Nat → Word} {a t s : Word}
  {coin : Coin} {m : Memory}

/-- The call state of the copy: the coin is at `a`, the record at `t`. -/
structure SpentSite (p : Permissions) (H : Heap (Data p)) (u : Nat → Word) (a t s : Word)
    (coin : Coin) (m : Memory) : Prop where
  /-- The coin. -/
  held : CoinAt p H a coin s m
  /-- Its script is short. -/
  few : coin.output.scriptPubKey.code.val.length ≤ coinScriptLimit
  /-- The program may use the record. -/
  record : Owned p.readable p.writable 8 (t, 40)
  /-- The record is in use. -/
  taken : H.Owned m t 40
  /-- The stack, with the two slots of the caller. -/
  stack : Owned p.readable p.writable 16 (u 2 - 4096#64, 4112)
  /-- It is in use. -/
  stackTaken : H.Owned m (u 2 - 4096#64) 4112
  /-- The record is apart from the coin. -/
  offCoin : Apart (t, 40) (a, 48) ∧ Apart (t, 40) (s, coin.output.scriptPubKey.code.val.length)
  /-- So is the stack. -/
  offStack : Apart (u 2 - 4096#64, 4112) (a, 48) ∧
    Apart (u 2 - 4096#64, 4112) (s, coin.output.scriptPubKey.code.val.length) ∧
    Apart (u 2 - 4096#64, 4112) (t, 40)
  /-- There is room for one block. -/
  room : ∃ k, H.room m (k + 1)
  /-- The coin. -/
  u10 : u 10 = a
  /-- The amount. -/
  u15 : u 15 = readLE m a 8
  /-- The coin again. -/
  u21 : u 21 = a
  /-- The largest size of a script inside its object. -/
  u24 : u 24 = 28#64
  /-- The record. -/
  u27 : u 27 = t

/-- The registers that the copy of one output keeps. -/
abbrev spentSaved : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The record is ready, and the loop may move to the next input. -/
def SpentDone (p : Permissions) (H : Heap (Data p)) (u : Nat → Word) (a t : Word) (coin : Coin)
    (m : Memory) (q : Nat → Word) (out : Memory) : Prop :=
  Keeps spentSaved q u ∧
    readLE out t 8 = readLE m a 8 ∧
    Since H [] [(u 2 - 4096#64, 4112), (t, 40)] 1 m out ∧
    ∃ d, TempScript p H (t + 8#64) coin.output.scriptPubKey.code.val d out ∧
      ∀ g ∈ scriptBlock d coin.output.scriptPubKey.code.val.length,
        g.1 ≠ 0#64 ∧ Unused H m g ∧ H.Owned out g.1 g.2

set_option maxRecDepth 65536 in
/-- The function copies one spent output into a record. -/
theorem leads_spentScript (code : Linked p CoreConnectRV64.image m)
    (heaps : lib.Covers (heapLibrary H))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (site : SpentSite p H u a t s coin m) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1832#64, u, m⟩
      (Reached (coreRV64CheckInputScriptsBase + 1956#64) (SpentDone p H u a t coin m)) := by
  obtain ⟨coinAt, few, record, taken, stack, stackTaken, ⟨offObject, offText⟩,
    ⟨offCoin', offText', offRecord⟩, room, u10, u15, u21, u24, u27⟩ := site
  obtain ⟨object, coinTaken, value, -, script, -, -⟩ := coinAt
  obtain ⟨scriptShown, scriptTaken, text, textTaken, small, wrap, place, same⟩ := script
  obtain ⟨n, length⟩ : ∃ n, coin.output.scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  rw [length] at text textTaken small wrap place offText offText' few
  unfold ScriptPlaced at place
  unfold coinScriptLimit at few
  have code' := code .checkInputScripts
  have loaded : ∀ heap, Frozen p m heap → Linked p CoreConnectRV64.image heap :=
    fun _ h => code.frozen h
  have sizeAt : a + 8#64 + 28#64 = a + 36#64 := by rw [BitVec.add_assoc]; rfl
  rw [sizeAt] at place
  have few' : n < 2 ^ 31 := by omega
  have offInline : n ≤ 28 → Apart (t + 8#64, n) (t + 36#64, 4) := fun short => by region
  have dst : n ≤ 28 → Owned p.readable p.writable 1 (t + 8#64, n) := fun short => by
    exact owned_slice record (o := 8) (k := n) (by omega)
  have edge : t.toNat + 40 ≤ 2 ^ 64 := record.read.1
  have wrapAt : n ≤ 28 → (t + 8#64).toNat + n < 2 ^ 64 := fun short => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have trunc (k : Nat) (lt : k < 2 ^ 31) :
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have finish (q : Nat → Word) (d : Word) (out : Memory) (kept : Keeps spentSaved q u)
      (value : readLE out t 8 = readLE m a 8)
      (size : readLE out (t + 36#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29))
      (since : Since H [] [(u 2 - 4096#64, 4112), (t, 40)] 1 m out)
      (place : TempScript p H (t + 8#64) coin.output.scriptPubKey.code.val d out)
      (blocks : ∀ g ∈ scriptBlock d n, g.1 ≠ 0#64 ∧ Unused H m g ∧ H.Owned out g.1 g.2) :
      Leads p lib ⟨coreRV64CheckInputScriptsBase + 1956#64, q, out⟩
        (Reached (coreRV64CheckInputScriptsBase + 1956#64) (SpentDone p H u a t coin m)) := by
    exact .done ⟨rfl, kept, value, since, d, place, length ▸ blocks⟩
  have slots : Part (u 2, 16) (u 2 - 4096#64, 4112) := by region
  have inline (q : Nat → Word) (mid : Memory) (short : n ≤ 28) (src : Word)
      (stores : Changes [(u 2, 16), (t, 40)] m mid) (value' : readLE mid t 8 = readLE m a 8)
      (size' : readLE mid (t + 36#64) 4 = BitVec.ofNat 64 n)
      (source : Shown p.readable 1 (src, n))
      (spelled : Spells src coin.output.scriptPubKey.code.val m) (off : Apart (t, 40) (src, n))
      (off' : Apart (u 2 - 4096#64, 4112) (src, n)) (u12 : q 12 = src) (u10' : q 10 = t + 8#64)
      (u15' : q 15 = src + BitVec.ofNat 64 n) (regs : Keeps spentSaved q u) :
      Leads p lib ⟨coreRV64CheckInputScriptsBase + 1930#64, q, mid⟩
        (Reached (coreRV64CheckInputScriptsBase + 1956#64) (SpentDone p H u a t coin m)) := by
    have own : ∀ g ∈ [(u 2, 16), (t, 40)], H.Owned m g.1 g.2 :=
      List.forall_mem_cons.mpr ⟨taken_part stackTaken slots,
        List.forall_mem_singleton.mpr taken⟩
    have write : ∀ g ∈ [(u 2, 16), (t, 40)], Span p.writable g.1 g.2 :=
      List.forall_mem_cons.mpr ⟨by region,
        List.forall_mem_singleton.mpr record.write⟩
    have still : Frozen p m mid := changes_frozen (p := p) stores write
    have copy := changes_copy stores (a := src) (n := n)
      (List.forall_mem_cons.mpr ⟨off'.mono slots,
        List.forall_mem_singleton.mpr off⟩)
    have text' : Spells src coin.output.scriptPubKey.code.val mid := fun i lt =>
      (copy i (length ▸ lt)).trans (spelled i lt)
    refine (leads_spentBytes (data := coin.output.scriptPubKey.code.val) (src := src)
      (d := t + 8#64) (loaded mid still) (length ▸ source) text'
      (length ▸ off.mono (part_slice (o := 8) (by omega)))
      (length ▸ dst short) (length ▸ wrapAt short) (length ▸ by omega) u12 u10'
      (length ▸ u15')).bind fun out ⟨at_, copied, spells, kept⟩ => ?_
    obtain ⟨pc, q', heap⟩ := out
    dsimp only at at_ copied spells kept
    subst at_
    rw [length] at copied
    have part : Part (t + 8#64, n) (t, 40) := part_slice (o := 8) (by omega)
    have size'' : readLE heap (t + 36#64) 4 = BitVec.ofNat 64 n :=
      (read_copied (changes_copy copied (List.forall_mem_singleton.mpr
        (offInline short)))).trans size'
    have value'' : readLE heap t 8 = readLE m a 8 :=
      (read_copied (changes_copy copied (List.forall_mem_singleton.mpr
        (show Apart (t + 8#64, n) (t, 8) by region)))).trans value'
    have all : Changes [(u 2, 16), (t, 40)] m heap := by region
    have inside : ∀ k ∈ spentSaved, k ∈ copyRest := by decide
    refine finish q' (t + 8#64) heap (fun k mem => (kept k (inside k mem)).trans (regs k mem))
      value''
      (by rwa [ite_eq_left short])
      (((Since.changes (H := H) all own).parts fun g mem => ?_).less (Nat.zero_le 1))
      ⟨?_, .inl ⟨length ▸ short, rfl⟩, length ▸ wrapAt short, spells⟩ fun g mem => ?_
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, slots⟩
      · exact ⟨g, .tail _ mem, .refl⟩
    · rw [length, ite_eq_left short, BitVec.add_assoc]
      exact size''
    · rw [scriptBlock, ite_eq_left short] at mem
      exact absurd mem List.not_mem_nil
  rcases place with ⟨size, short, at_⟩ | ⟨size, ptr⟩
  · rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd short no
    rv_run code' 1930
    rw [up_down (by omega), ← BitVec.add_assoc]
    subst at_
    refine leads_pause (known := fun mid => Changes [(u 2, 16), (t, 40)] m mid ∧
      readLE mid t 8 = readLE m a 8 ∧ readLE mid (t + 36#64) 4 = BitVec.ofNat 64 n)
      ⟨by region, by rv_fact, by rv_fact; rw [BitVec.ushiftRight_zero]; exact trunc n few'⟩ ?_
    rintro mid ⟨stores, value', size'⟩
    exact inline _ mid short (a + 8#64) stores value' size' text same offText offText'
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  · rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
    have count : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 29) +
        18446744073709551587#64)) = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 0#64)) = _
      rw [BitVec.add_zero]
      exact sext_word (by omega)
    rv_run code' 2736 1876
    rw [count, toNat_small (by omega)]
    refine leads_branch (fun short => ?_) fun long => ?_
    · rv_run code' 1930
      rw [BitVec.add_comm _ s]
      refine leads_pause (known := fun mid => Changes [(u 2, 16), (t, 40)] m mid ∧
        readLE mid t 8 = readLE m a 8 ∧ readLE mid (t + 36#64) 4 = BitVec.ofNat 64 n)
        ⟨by region, by rv_fact, by rv_fact; rw [BitVec.ushiftRight_zero]; exact trunc n few'⟩ ?_
      rintro mid ⟨stores, value', size'⟩
      exact inline _ mid short s stores value' size' text same offText offText'
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · have code' := code .checkInputScripts
      rv_run code'
      have costs : units n = 1 := by
        unfold units
        omega
      have small : n ≤ largeLimit := few.trans (by decide)
      rw [up_down (by omega)]
      refine leads_pause (known := fun mid => Changes [(u 2, 16), (t, 40)] m mid ∧
        readLE mid t 8 = readLE m a 8 ∧ readLE mid (u 2) 4 = BitVec.ofNat 64 n ∧
        readLE mid (u 2 + 8#64) 8 = BitVec.ofNat 64 (n + 29))
        ⟨by region, by rv_fact, by rv_fact; rw [BitVec.ushiftRight_zero]; exact trunc n few',
          by rv_fact⟩ ?_
      rintro mid ⟨stores, value', low, high⟩
      have own : ∀ g ∈ [(u 2, 16), (t, 40)], H.Owned m g.1 g.2 :=
        List.forall_mem_cons.mpr ⟨taken_part stackTaken slots,
          List.forall_mem_singleton.mpr taken⟩
      have early : Since H [] [(u 2, 16), (t, 40)] 0 m mid := Since.changes stores own
      have room' : ∃ k, H.room mid (k + units n) := by
        obtain ⟨k, room⟩ := room
        exact ⟨k, costs ▸ early.room _ room⟩
      rv_heap (leads_malloc (n := n) (some := by omega) (small := small) (room := room')
        heaps) with q fin same' keeps grant
      obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
      rw [q10] at grant
      have mine {x : Word} {k : Nat} (own : H.Owned m x k) : H.Owned mid x k := early.owned own
      have kept' {x : Word} {k : Nat} (own : H.Owned m x k)
          (gap : Apart (u 2 - 4096#64, 4096) (x, k)) : Copy mid fin x x k :=
        keeps_copy grant.keeps (mine own) (List.forall_mem_singleton.mpr gap)
      have above : Apart (u 2 - 4096#64, 4096) (u 2, 16) := by region
      have below : Part (u 2 - 4096#64, 4096) (u 2 - 4096#64, 4112) := by region
      have recordKept : Copy mid fin t t 40 := kept' taken (offRecord.mono below)
      have coinKept : Copy mid fin a a 48 := kept' coinTaken (offCoin'.mono below)
      have textKept : Copy mid fin s s n := kept' textTaken (offText'.mono below)
      have slotKept : Copy mid fin (u 2) (u 2) 16 := kept' (taken_part stackTaken slots) above
      have coinStores : Copy m mid a a 48 := changes_copy stores
        (List.forall_mem_cons.mpr ⟨offCoin'.mono slots,
          List.forall_mem_singleton.mpr offObject⟩)
      have textStores : Copy m mid s s n := changes_copy stores
        (List.forall_mem_cons.mpr ⟨offText'.mono slots,
          List.forall_mem_singleton.mpr offText⟩)
      have low' : readLE fin (u 2) 4 = BitVec.ofNat 64 n := by rv_fact
      have high' : readLE fin (u 2 + 8#64) 8 = BitVec.ofNat 64 (n + 29) := by rv_fact
      have size' : readLE fin (a + 36#64) 4 = BitVec.ofNat 64 (n + 29) := by rv_fact
      have ptr' : readLE fin (a + 8#64) 8 = s := by rv_fact
      have value'' : readLE fin t 8 = readLE m a 8 := by rv_fact
      have q2 : q 2 = u 2 := by rv_fact
      have q21 : q 21 = a := by rv_fact
      have q24 : q 24 = 28#64 := by rv_fact
      have q27 : q 27 = t := by rv_fact
      have regs : Keeps spentSaved q u := by rv_keeps
      have code' := loaded fin ((changes_frozen (p := p) stores
        (List.forall_mem_cons.mpr ⟨by region,
          List.forall_mem_singleton.mpr record.write⟩)).trans same') .checkInputScripts
      have nonzero : d ≠ 0#64 := grant.nonzero
      have granted := fun _ : Unit => grant
      have after : ∀ next, Frozen p fin next → Frozen p m next := fun _ h =>
        (((changes_frozen (p := p) stores (List.forall_mem_cons.mpr ⟨by region,
          List.forall_mem_singleton.mpr record.write⟩)).trans same').trans h)
      rv_run code'
      rw [ite_eq_right nonzero]
      rv_run code' 1912
      rw [sext_word (by omega)]
      refine leads_pause (known := fun heap => Changes [(t, 40)] fin heap ∧
        readLE heap t 8 = readLE m a 8 ∧ readLE heap (t + 36#64) 4 = BitVec.ofNat 64 (n + 29) ∧
        readLE heap (t + 8#64) 8 = d ∧ readLE heap (a + 36#64) 4 = BitVec.ofNat 64 (n + 29) ∧
        readLE heap (a + 8#64) 8 = s)
        ⟨by region, by rv_fact, by rv_fact; rw [BitVec.ushiftRight_zero]; exact trunc _ (by omega),
          by rv_fact, by rv_fact, by rv_fact⟩ ?_
      rintro heap ⟨late, value3, size3, place3, coinSize, coinPtr⟩
      have finOwn : H.Owned fin t 40 := fun i lt => (granted ()).taken _ (mine taken i lt)
      have still : Frozen p m heap :=
        after heap (changes_frozen late (List.forall_mem_singleton.mpr record.write))
      have code'' := loaded heap still .checkInputScripts
      rv_run code''
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
      rv_run code'' 1930
      have count : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 29) +
          18446744073709551587#64)) = BitVec.ofNat 64 n := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 0#64)) = _
        rw [BitVec.add_zero]
        exact sext_word (by omega)
      rw [count, BitVec.add_comm _ s]
      have fresh : Unused H mid (d, n) := unused_grant (granted ())
      have gapText : Apart (d, n) (s, n) := fresh.apart (mine textTaken)
      have gapRecord : Apart (d, n) (t, 40) := fresh.apart (mine taken)
      have own : Owned p.readable p.writable 1 (d, n) := by
        have := owned_slice (grant_owned (granted ())) (o := 0) (k := n) (by omega)
        rwa [BitVec.add_zero] at this
      have textHeap : Spells s coin.output.scriptPubKey.code.val heap := fun i lt => by
        have lt' : i < n := length ▸ lt
        exact ((changes_copy late (List.forall_mem_singleton.mpr offText)) i lt').trans
          ((textKept i lt').trans ((textStores i lt').trans (same i lt)))
      refine (leads_spentBytes (data := coin.output.scriptPubKey.code.val) (src := s)
        (d := d) (loaded heap still) (length ▸ text) textHeap (length ▸ gapText)
        (length ▸ own) (length ▸ (granted ()).fits) (length ▸ by omega) (by rv_fact)
        (by rv_fact)
        (length ▸ by rv_fact)).bind fun out ⟨at_, copied, spells, kept⟩ => ?_
      obtain ⟨pc, q', last⟩ := out
      dsimp only at at_ copied spells kept
      subst at_
      rw [length] at copied
      have finLater : Since H [] [(t, 40), (d, n)] 0 fin last := by
        refine Since.changes (H := H) (show Changes [(t, 40), (d, n)] fin last by
          intro x out
          exact (copied x fun g mem => out g (by
              rw [List.mem_singleton.mp mem]; exact .tail _ (.head _))).trans
            (late x fun g mem => out g (by rw [List.mem_singleton.mp mem]; exact .head _))) ?_
        exact List.forall_mem_cons.mpr ⟨finOwn,
          List.forall_mem_singleton.mpr (Heap.block_owned (granted ()).live)⟩
      have live : H.block last d n :=
        finLater.blocks _ _ (by omega) nonzero (granted ()).live (by simp)
      have copy : Copy heap last t t 40 := changes_copy copied
        (List.forall_mem_singleton.mpr gapRecord)
      have value4 : readLE last t 8 = readLE m a 8 := by rv_fact
      have size4 : readLE last (t + 36#64) 4 = BitVec.ofNat 64 (n + 29) := by rv_fact
      have place4 : readLE last (t + 8#64) 8 = d := by rv_fact
      have all : Since H [] [(u 2 - 4096#64, 4112), (t, 40)] 1 m last := by
        have first : Since H [] [(u 2 - 4096#64, 4112), (t, 40)] 0 m mid := early.parts
          fun g mem => by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact ⟨_, .head _, slots⟩
            · exact ⟨g, .tail _ mem, .refl⟩
        have second : Since H [] [(u 2 - 4096#64, 4112), (t, 40)] 1 mid fin :=
          ((Since.grant (granted ())).parts (List.forall_mem_singleton.mpr
            ⟨_, .head _, below⟩)).less (by omega)
        exact (first.trans second (by simp) fun g mem => .inl ⟨g, mem, .refl⟩).trans
          finLater (by simp) (List.forall_mem_cons.mpr ⟨.inl ⟨_, .tail _ (.head _), .refl⟩,
            List.forall_mem_singleton.mpr (.inr (fresh.since early))⟩)
      refine finish q' d last (fun k mem => (kept k (by revert k mem; decide)).trans ?_) value4
        (by rw [ite_eq_right (by omega)]; exact size4) all
        ⟨by rw [BitVec.add_assoc, length, ite_eq_right (by omega)]; exact size4,
          .inr ⟨length ▸ by omega, place4, length ▸ own, length ▸ live⟩,
          length ▸ (granted ()).fits, spells⟩ fun g mem => ?_
      · have base : Keeps spentSaved (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 15
            (s + BitVec.ofNat 64 n)) 14 (BitVec.ofNat 64 (n + 29))) 12 s) u := by rv_keeps
        exact base k mem
      · rw [scriptBlock, ite_eq_right (by omega)] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨nonzero, fresh.since early, Heap.block_owned live⟩

end BtcLean.Impl.ISA.RV64.Chain
