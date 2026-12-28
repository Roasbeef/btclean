import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.OneRange
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptObject
import BtcLean.Impl.ISA.RV64.Parse.MadeRows

/-!
# The object for a script check

A round of the loop reads the record of the spent output. It builds an object with the amount and a
copy of the script, and it calls the check. A long script gets a block from `malloc`.

Checked claims:

* `leads_scriptBuild`: the check gets the object of input `i`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u q : Nat → Word} {cell b d src : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {coin : Coin} {F : List (Word × Nat)}
  {m entry mm mid : Memory} {i : Nat} {cost : Nat → Nat} {outs : List (List UInt8 × Word)}

/-- The offset of a record as the program computes it. -/
private theorem offset (n : Nat) :
    (BitVec.ofNat 64 n <<< 2 + BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (40 * n) := by
  rw [show 40 * n = n * 40 by omega, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

/-- The shift drops what the load added by its sign. -/
private theorem shifted (x : Word) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x))) <<< 32 =
      BitVec.setWidth 64 (BitVec.setWidth 32 x) <<< 32 := by
  bv_decide

/-- The mask keeps an index of 32 bits. -/
private theorem masked (x : Word) (small : x.toNat < 2 ^ 32) : x &&& 0xffffffff#64 = x := by
  have : x < 0x100000000#64 := by
    rw [BitVec.lt_def]
    exact small
  bv_decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
/-- A round builds the object of input `i` and calls the check. -/
theorem leads_scriptBuild (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (run : ScriptRun p H K r tx coins b outs m entry)
    (heaps : lib.Covers (heapLibrary H))
    (loop : ScriptLoop p lib H K cell r flags tx coins b cost entry i u mm)
    (lt : i < coins.length)
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (room : ∃ k, H.room mm (k + 1))
    (u8 : u 9 = BitVec.ofNat 64 i) (u14 : u 14 = BitVec.ofNat 64 i) (u24 : u 24 = b) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 534#64, u, mm⟩ fun out =>
      ∃ d, ScriptCall p lib H K cell r flags tx coins coins[i] b outs i u mm d out := by
  have stack := site.stack
  have code := loop.saved.code .checkInputScripts
  have keep := loop.saved.host.keep
  have ready := run.ready_after loop.since
  have length : outs.length = coins.length := by
    simpa using congrArg List.length ready.scripts
  have lt' : i < outs.length := length ▸ lt
  have text : outs[i].1 = coins[i].output.scriptPubKey.code.val := by
    have := congrArg (·[i]?) ready.scripts
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt', List.getElem?_eq_getElem lt,
      Option.map_some, Option.some.injEq] at this
    exact this
  have script := ready.spent.rows i lt'
  rw [text] at script
  have amount := ready.amounts i lt
  have small : coins[i].output.scriptPubKey.code.val.length ≤ 10000 :=
    few _ (List.getElem_mem lt)
  have many := site.fit.many
  rw [← run.count] at many
  unfold largeLimit at many
  have own := ready.spent.own
  rw [length] at own
  have u2 := loop.u2
  have u20 := loop.u20
  have stackEntry : H.Owned entry (scriptStack r).1 (scriptStack r).2 :=
    run.taken _ (.tail _ List.mem_cons_self)
  have stackMm : H.Owned mm (r 2 - 1048576#64) 1048592 := loop.since.owned stackEntry
  obtain ⟨n, hn⟩ : ∃ n, coins[i].output.scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, (if n ≤ 28 then n else n + 29) = k := ⟨_, rfl⟩
  have klt : k < 2 ^ 31 := by
    rw [← hk]
    split <;> omega
  have size : readLE mm (b + (BitVec.ofNat 64 (40 * i) + 36#64)) 4 = BitVec.ofNat 64 k := by
    have at36 : b + BitVec.ofNat 64 (40 * i + 8) + 28#64 =
        b + (BitVec.ofNat 64 (40 * i) + 36#64) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have := script.size
    rwa [at36, hn, hk] at this
  rv_run code 544
  rw [offset]
  have record (o n : Nat) (fit : o + n ≤ 40) :
      Owned p.readable p.writable 1 (b + BitVec.ofNat 64 (40 * i + o), n) :=
    owned_slice own (by omega)
  rv_run code 570
  refine leads_pause (known := fun mid => Changes [(r 2 - 384#64, 40)] mm mid ∧
    readLE mid (r 2 - 384#64) 8 = coins[i].output.value.toBitVec)
    ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stores, value⟩
  have header : Span p.writable (r 2 - 384#64) 40 :=
    span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
  have frozenMid : Frozen p mm mid :=
    changes_frozen (p := p) stores (List.forall_mem_singleton.mpr header)
  have kept' (x : Word) (j : Nat) (clear : Apart (r 2 - 384#64, 40) (x, j)) : Copy mm mid x x j :=
    changes_copy stores (List.forall_mem_singleton.mpr clear)
  have savedMid : ScriptSaved p lib cell r flags mid :=
    loop.saved.copied frozenMid (kept' (r 2 - 736#64) 8 (by region))
      (kept' (r 2 - 720#64) 8 (by region)) (kept' (r 2 - 704#64) 8 (by region))
      (kept' (r 2 - 644#64) 4 (by region)) (kept' (r 2 - 120#64) 120 (by region))
  have codeMid := savedMid.code .checkInputScripts
  rw [sext_word klt]
  have count : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_run codeMid 574 826
  by_cases short : n ≤ 28
  · have same : k = n := by rw [← hk, if_pos short]
    rw [ite_eq_left (show (BitVec.ofNat 64 k).toNat ≤ 28 by omega)]
    have before := fun _ : Unit => (And.intro frozenMid (And.intro savedMid
      (And.intro stores value)))
    rv_run codeMid 652
    have n28 : k ≤ 28 := by omega
    have record' : b + (BitVec.ofNat 64 (40 * i) + 8#64) = b + BitVec.ofNat 64 (40 * i + 8) := by
      rw [BitVec.ofNat_add]
    have object : Owned p.readable p.writable 8 (r 2 - 384#64, 80) := by region
    have place : r 2 - 376#64 = r 2 - 384#64 + BitVec.ofNat 64 8 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have word : Span p.writable (r 2 - 348#64) 4 :=
      span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
    refine leads_pause (known := fun next => Changes [(r 2 - 348#64, 4)] mid next ∧
      readLE next (r 2 - 348#64) 4 = BitVec.ofNat 64 k)
      ⟨by region, by
        rv_fact
        rw [BitVec.ushiftRight_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, count]
        omega⟩ ?_
    rintro next ⟨written, sizeNext⟩
    obtain ⟨framedMid, savedAt, stored, amountAt⟩ := before ()
    have keptNext (x : Word) (j : Nat) (clear : Apart (r 2 - 348#64, 4) (x, j)) :
        Copy mid next x x j := changes_copy written (List.forall_mem_singleton.mpr clear)
    have keptMid (x : Word) (j : Nat) (clear : Apart (r 2 - 384#64, 40) (x, j)) :
        Copy mm mid x x j := changes_copy stored (List.forall_mem_singleton.mpr clear)
    have frozenNext : Frozen p mid next :=
      changes_frozen (p := p) written (List.forall_mem_singleton.mpr word)
    have savedNext : ScriptSaved p lib cell r flags next :=
      savedAt.copied frozenNext (keptNext (r 2 - 736#64) 8 (by region))
        (keptNext (r 2 - 720#64) 8 (by region)) (keptNext (r 2 - 704#64) 8 (by region))
        (keptNext (r 2 - 644#64) 4 (by region)) (keptNext (r 2 - 120#64) 120 (by region))
    have both (x : Word) (j : Nat) (one : Apart (r 2 - 384#64, 40) (x, j))
        (two : Apart (r 2 - 348#64, 4) (x, j)) : Copy mm next x x j := fun o lt' =>
      (keptNext x j two o lt').trans (keptMid x j one o lt')
    have vector : Apart (scriptStack r) (b, 40 * coins.length) := by
      rw [← length]
      exact run.apart _ List.mem_cons_self _ (.tail _ List.mem_cons_self)
    have textOff (q : Word × Nat) (part : Part q (scriptStack r)) :
        Apart q (b + BitVec.ofNat 64 (40 * i + 8), n) :=
      (vector.mono part).mono_right (part_slice (by omega))
    have since : Since H [] [scriptStack r] 1 mm next := by
      have one : Since H [] [(r 2 - 384#64, 40)] 0 mm mid := Since.changes stored
        (List.forall_mem_singleton.mpr (taken_part stackMm
          (show Part (r 2 - 384#64, 40) (r 2 - 1048576#64, 1048592) by region)))
      have two : Since H [] [(r 2 - 348#64, 4)] 0 mid next := Since.changes written
        (List.forall_mem_singleton.mpr (one.owned (taken_part stackMm
          (show Part (r 2 - 348#64, 4) (r 2 - 1048576#64, 1048592) by region))))
      have first := one.parts (T := [scriptStack r])
        (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      exact (first.trans two (by simp) (List.forall_mem_singleton.mpr
        (.inl ⟨_, .head _, by region⟩))).less (by omega)
    have source : Shown p.readable 1 (b + BitVec.ofNat 64 (40 * i + 8), n) :=
      shown_slice own.toShown (by omega)
    have spelled : Spells (b + BitVec.ofNat 64 (40 * i + 8))
        coins[i].output.scriptPubKey.code.val next := by
      have at_ : outs[i].2 = b + BitVec.ofNat 64 (40 * i + 8) := by
        rcases script.place with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have old := script.same
      rw [at_] at old
      refine old.copied ?_
      rw [hn]
      exact both _ _ (textOff _ (by region)) (textOff _ (by region))
    refine (leads_scriptObject (mid := next) (d := r 2 - 376#64)
      (src := b + BitVec.ofNat 64 (40 * i + 8)) site run loop (List.getElem?_eq_getElem lt)
      since (framedMid.trans frozenNext) savedNext
      ((read_copied (both (r 2 - 712#64) 8 (by region) (by region))).trans loop.mask)
      ((read_copied (both (r 2 - 728#64) 8 (by region) (by region))).trans loop.check)
      (both (r 2 - 608#64) 32 (by region) (by region))
      ((read_copied (keptNext (r 2 - 384#64) 8 (by region))).trans amountAt)
      (by rw [hn, hk]; exact sizeNext)
      (by rw [hn]; exact .inl ⟨short, rfl⟩) (few _ (List.getElem_mem lt))
      (by
        have := (object.write.field 8 29 (by omega)).1
        rw [← place] at this
        omega)
      (by rw [hn]; exact since.owned (taken_part stackMm (by
        have : Part (r 2 - 376#64, 28) (scriptStack r) := by region
        exact Part.trans (.head short) this)))
      (by rw [hn]; exact source) spelled
      (by
        rw [hn]
        have : Part (r 2 - 376#64, 28) (scriptStack r) := by region
        exact textOff _ (Part.trans (.head short) this))
      ?q2 ?q10 ?q12 ?q14 ?q15 ?kept).mono fun out call => ⟨_, call⟩
    case q2 => rv_fact
    case q10 => rv_fact
    case q12 =>
      rv_fact
      rw [show r 2 + 18446744073709550972#64 = r 2 - 644#64 by
        rw [BitVec.sub_eq_add_neg]; rfl, loop.u25, loop.saved.mask, shifted, masked]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    case q14 =>
      rv_fact
      rw [up_down (by omega), hn, same, record', BitVec.add_comm]
      exact BitVec.add_assoc _ _ _
    case q15 => rv_fact; try exact record'
    case kept => rv_keeps
  · have long : 28 < n := by omega
    have same : k = n + 29 := by rw [← hk, if_neg short]
    rw [ite_eq_right (show ¬(BitVec.ofNat 64 k).toNat ≤ 28 by omega)]
    rv_run codeMid
    have length29 : BitVec.ofNat 64 k + 18446744073709551587#64 = BitVec.ofNat 64 n := by
      rw [same, BitVec.ofNat_add, BitVec.add_assoc,
        show BitVec.ofNat 64 29 + 18446744073709551587#64 = 0#64 by decide, BitVec.add_zero]
    rw [length29, sext_word (by omega)]
    have countN : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (show ¬(BitVec.ofNat 64 n).toNat ≤ 28 by omega)]
    have before := fun _ : Unit => (And.intro frozenMid (And.intro savedMid
      (And.intro stores value)))
    rv_run codeMid
    refine leads_pause (known := fun next => Changes [(r 2 - 752#64, 16)] mid next ∧
      readLE next (r 2 - 744#64) 8 =
        BitVec.signExtend 64 (BitVec.setWidth 32 (readLE mm (r 2 - 644#64) 4)) ∧
      readLE next (r 2 - 752#64) 4 = BitVec.ofNat 64 n)
      ⟨by region, by rv_fact, by
        rv_fact
        rw [BitVec.ushiftRight_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, countN]
        omega⟩ ?_
    rintro next ⟨spills, flagAt, lenAt⟩
    obtain ⟨framedMid, savedAt, stored, amountAt⟩ := before ()
    have spillSpan : Span p.writable (r 2 - 752#64) 16 :=
      span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
    have frozenNext : Frozen p mid next :=
      changes_frozen (p := p) spills (List.forall_mem_singleton.mpr spillSpan)
    have keptNext (x : Word) (j : Nat) (clear : Apart (r 2 - 752#64, 16) (x, j)) :
        Copy mid next x x j := changes_copy spills (List.forall_mem_singleton.mpr clear)
    have keptMid (x : Word) (j : Nat) (clear : Apart (r 2 - 384#64, 40) (x, j)) :
        Copy mm mid x x j := changes_copy stored (List.forall_mem_singleton.mpr clear)
    have both (x : Word) (j : Nat) (one : Apart (r 2 - 384#64, 40) (x, j))
        (two : Apart (r 2 - 752#64, 16) (x, j)) : Copy mm next x x j := fun o lt' =>
      (keptNext x j two o lt').trans (keptMid x j one o lt')
    have one : Since H [] [(r 2 - 384#64, 40)] 0 mm mid := Since.changes stored
      (List.forall_mem_singleton.mpr (taken_part stackMm
        (show Part (r 2 - 384#64, 40) (r 2 - 1048576#64, 1048592) by region)))
    have two : Since H [] [(r 2 - 752#64, 16)] 0 mid next := Since.changes spills
      (List.forall_mem_singleton.mpr (one.owned (taken_part stackMm
        (show Part (r 2 - 752#64, 16) (r 2 - 1048576#64, 1048592) by region))))
    have toNext : Since H [] [scriptStack r] 0 mm next :=
      (one.parts (T := [scriptStack r])
        (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans two (by simp)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
    have roomNext : ∃ j, H.room next (j + units n) := by
      obtain ⟨j, room⟩ := room
      have unit : units n = 1 := by
        unfold units
        omega
      exact ⟨j, unit ▸ toNext.room _ room⟩
    have savedNext : ScriptSaved p lib cell r flags next :=
      savedAt.copied frozenNext (keptNext (r 2 - 736#64) 8 (by region))
        (keptNext (r 2 - 720#64) 8 (by region)) (keptNext (r 2 - 704#64) 8 (by region))
        (keptNext (r 2 - 644#64) 4 (by region)) (keptNext (r 2 - 120#64) 120 (by region))
    have nbound : n ≤ largeLimit := by
      unfold largeLimit
      omega
    have before2 := fun _ : Unit => (And.intro (framedMid.trans frozenNext) (And.intro toNext
      (And.intro savedNext (And.intro amountAt (And.intro flagAt lenAt)))))
    have keep := savedNext.host.keep
    rw [up_down (by omega)]
    rv_heap (leads_malloc (n := n) (some := by omega) (small := nbound) (room := roomNext)
      heaps) with q fin same' keeps grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    obtain ⟨framedNext, sinceNext, savedN, amountN, flagN, lenN⟩ := before2 ()
    have stackNext : H.Owned next (r 2 - 1048576#64) 1048592 := sinceNext.owned stackMm
    have keptFin (x : Word) (j : Nat) (own : H.Owned next x j)
        (gap : Apart (r 2 - 752#64 - 4096#64, 4096) (x, j)) : Copy next fin x x j :=
      keeps_copy keeps own (List.forall_mem_singleton.mpr gap)
    have slotKept (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752)) :
        Copy next fin x x j :=
      keptFin x j (taken_part stackNext (part.trans (by region)))
        ((show Apart (r 2 - 752#64 - 4096#64, 4096) (r 2 - 752#64, 752) by region).mono_right part)
    have savedFin : ScriptSaved p lib cell r flags fin :=
      savedN.copied same' (slotKept (r 2 - 736#64) 8 (by region))
        (slotKept (r 2 - 720#64) 8 (by region)) (slotKept (r 2 - 704#64) 8 (by region))
        (slotKept (r 2 - 644#64) 4 (by region)) (slotKept (r 2 - 120#64) 120 (by region))
    have flagFin : readLE fin (r 2 - 744#64) 8 =
        BitVec.signExtend 64 (BitVec.setWidth 32 (readLE mm (r 2 - 644#64) 4)) :=
      (read_copied (slotKept (r 2 - 744#64) 8 (by region))).trans flagN
    have lenFin : readLE fin (r 2 - 752#64) 4 = BitVec.ofNat 64 n :=
      (read_copied (slotKept (r 2 - 752#64) 4 (by region))).trans lenN
    have q2 : q 2 = r 2 - 752#64 := by rv_fact
    have q9 : q 9 = BitVec.ofNat 64 i := by rv_fact
    have q21 : q 21 = BitVec.ofNat 64 k := by rv_fact
    have q24 : q 24 = b + BitVec.ofNat 64 (40 * i) := by rv_fact
    have q25 : q 25 = 0xffffffff#64 := by
      have u25 := loop.u25
      rv_fact
    have q27 : q 27 = BitVec.ofNat 64 n := by rv_fact
    have codeFin := savedFin.code .checkInputScripts
    have nonzero : d ≠ 0#64 := grant.nonzero
    rv_run codeFin
    rw [ite_eq_right nonzero]
    have framedFin := fun _ : Unit => framedNext.trans same'
    rv_run codeFin 652
    -- The record of the spent output and the old script block.
    obtain ⟨src, hsrc⟩ : ∃ src, outs[i].2 = src := ⟨_, rfl⟩
    obtain ⟨at8, ownSrc, blockSrc⟩ : readLE mm (b + BitVec.ofNat 64 (40 * i + 8)) 8 = src ∧
        Owned p.readable p.writable 1 (src, n) ∧ H.block mm src n := by
      rcases script.place with ⟨h, -⟩ | ⟨-, ptr, own', block'⟩
      · omega
      · exact ⟨hsrc ▸ ptr, hsrc ▸ hn ▸ own', hsrc ▸ hn ▸ block'⟩
    have vectorMm : H.Owned mm b (40 * coins.length) :=
      length ▸ Heap.block_owned ready.spent.live
    have vector : Apart (scriptStack r) (b, 40 * coins.length) := by
      rw [← length]
      exact run.apart _ List.mem_cons_self _ (.tail _ List.mem_cons_self)
    have textApart : Apart (scriptStack r) (src, n) := by
      refine run.apart (src, n) (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨outs[i], List.getElem_mem lt', ?_⟩)) _ (.tail _ List.mem_cons_self)
      rw [scriptBlock, text, hn, if_neg short, hsrc]
      exact List.mem_singleton.mpr rfl
    have srcMm : H.Owned mm src n := Heap.block_owned blockSrc
    have fresh : Unused H mm (d, n) := (unused_grant grant).since sinceNext
    have recordPart : Part (b + BitVec.ofNat 64 (40 * i + 8), 8) (b, 40 * coins.length) :=
      part_slice (by omega)
    have grantSince : Since H [] [(r 2 - 752#64 - 4096#64, 4096)] (units n) next fin :=
      Since.grant grant
    have toFin : Since H [] [scriptStack r] (0 + units n) mm fin :=
      sinceNext.trans grantSince (by simp)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
    have stackFin : H.Owned fin (r 2 - 1048576#64) 1048592 := toFin.owned stackMm
    have copied {x : Word} {j : Nat} (own : H.Owned mm x j) (off : Apart (scriptStack r) (x, j)) :
        Copy mm fin x x j :=
      toFin.copy own (List.forall_mem_singleton.mpr off)
    have recordFin : readLE fin (b + (BitVec.ofNat 64 (40 * i) + 8#64)) 8 = src := by
      rw [show b + (BitVec.ofNat 64 (40 * i) + 8#64) = b + BitVec.ofNat 64 (40 * i + 8) by
        rw [BitVec.ofNat_add]]
      exact (read_copied (copied (taken_part vectorMm recordPart)
        (vector.mono_right recordPart))).trans at8
    have header : Span p.writable (r 2 - 376#64) 32 :=
      span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
    have recordOff : Apart (r 2 - 376#64, 32) (b + (BitVec.ofNat 64 (40 * i) + 8#64), 8) := by
      rw [show b + (BitVec.ofNat 64 (40 * i) + 8#64) = b + BitVec.ofNat 64 (40 * i + 8) by
        rw [BitVec.ofNat_add]]
      exact (vector.mono (show Part (r 2 - 376#64, 32) (scriptStack r) by region)).mono_right
        recordPart
    have readAfter : readLE
        (Btcd.RiscV.storeLE 4
          (Btcd.RiscV.storeLE 8
            (Btcd.RiscV.storeLE 4 fin (r 2 + 18446744073709551268#64) (BitVec.ofNat 64 k))
            (r 2 + 18446744073709551240#64) d)
          (r 2 + 18446744073709551248#64)
          (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))))
        (b + (BitVec.ofNat 64 (40 * i) + 8#64)) 8 = src := by
      refine (read_copied (changes_copy (rs := [(r 2 - 376#64, 32)]) ?_
        (List.forall_mem_singleton.mpr recordOff))).trans recordFin
      region
    rw [readAfter]
    refine leads_pause (known := fun last => Changes [(r 2 - 376#64, 32)] fin last ∧
      readLE last (r 2 - 348#64) 4 = BitVec.ofNat 64 k ∧
      readLE last (r 2 - 376#64) 8 = d) ⟨by region, by
        rv_fact
        rw [BitVec.ushiftRight_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, count]
        omega, by rv_fact⟩ ?_
    rintro last ⟨written, sizeLast, ptrLast⟩
    have frozenLast : Frozen p fin last :=
      changes_frozen (p := p) written (List.forall_mem_singleton.mpr header)
    have keptLast (x : Word) (j : Nat) (clear : Apart (r 2 - 376#64, 32) (x, j)) :
        Copy fin last x x j := changes_copy written (List.forall_mem_singleton.mpr clear)
    have writtenSince : Since H [] [(r 2 - 376#64, 32)] 0 fin last := Since.changes written
      (List.forall_mem_singleton.mpr (taken_part stackFin
        (show Part (r 2 - 376#64, 32) (r 2 - 1048576#64, 1048592) by region)))
    have since : Since H [] [scriptStack r] 1 mm last := by
      have unit : units n = 1 := by
        unfold units
        omega
      have all := toFin.trans writtenSince (by simp)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .head _,
          show Part (r 2 - 376#64, 32) (scriptStack r) by region⟩))
      rwa [unit] at all
    have savedLast : ScriptSaved p lib cell r flags last :=
      savedFin.copied frozenLast (keptLast (r 2 - 736#64) 8 (by region))
        (keptLast (r 2 - 720#64) 8 (by region)) (keptLast (r 2 - 704#64) 8 (by region))
        (keptLast (r 2 - 644#64) 4 (by region)) (keptLast (r 2 - 120#64) 120 (by region))
    have whole (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 736#64, 352))
        (other : Apart (r 2 - 752#64, 16) (x, j)) : Copy mm last x x j := by
      have inStack : Part (x, j) (r 2 - 752#64, 752) := part.trans (by region)
      have one' : Apart (r 2 - 384#64, 40) (x, j) :=
        (show Apart (r 2 - 384#64, 40) (r 2 - 736#64, 352) by region).mono_right part
      have two' : Apart (r 2 - 376#64, 32) (x, j) :=
        (show Apart (r 2 - 376#64, 32) (r 2 - 736#64, 352) by region).mono_right part
      have mmMid : Copy mm mid x x j := changes_copy stored (List.forall_mem_singleton.mpr one')
      have midNext : Copy mid next x x j := changes_copy spills
        (List.forall_mem_singleton.mpr other)
      exact fun o lt' => (keptLast x j two' o lt').trans
        ((slotKept x j inStack o lt').trans ((midNext o lt').trans (mmMid o lt')))
    have vectorLast : readLE last (r 2 - 384#64) 8 = coins[i].output.value.toBitVec := by
      have midNext : Copy mid next (r 2 - 384#64) (r 2 - 384#64) 8 :=
        changes_copy spills (List.forall_mem_singleton.mpr (by region))
      have nextFin : Copy next fin (r 2 - 384#64) (r 2 - 384#64) 8 :=
        keptFin _ _ (taken_part (sinceNext.owned stackMm) (show Part (r 2 - 384#64, 8)
          (r 2 - 1048576#64, 1048592) by region)) (by region)
      have finLast : Copy fin last (r 2 - 384#64) (r 2 - 384#64) 8 :=
        keptLast _ _ (by region)
      exact (read_copied fun o lt' => (finLast o lt').trans
        ((nextFin o lt').trans (midNext o lt'))).trans amountN
    have textLast : Spells src coins[i].output.scriptPubKey.code.val last := by
      have old := script.same
      rw [hsrc] at old
      refine old.copied ?_
      rw [hn]
      exact fun o lt' => (keptLast src n
        (textApart.mono (show Part (r 2 - 376#64, 32) (scriptStack r) by region)) o lt').trans
          (copied srcMm textApart o lt')
    refine (leads_scriptObject (mid := last) (d := d) (src := src) site run loop
      (List.getElem?_eq_getElem lt) since ((framedFin ()).trans frozenLast) savedLast
      ((read_copied (whole (r 2 - 712#64) 8 (by region) (by region))).trans loop.mask)
      ((read_copied (whole (r 2 - 728#64) 8 (by region) (by region))).trans loop.check)
      (whole (r 2 - 608#64) 32 (by region) (by region))
      vectorLast
      (by rw [hn, hk]; exact sizeLast)
      (by
        rw [hn]
        have owned8 := grant_owned grant
        refine .inr ⟨long, ptrLast, ⟨⟨Nat.mod_one _, owned8.read⟩, owned8.write⟩, ?_,
          fresh, grant.nonzero⟩
        have same4 := (Heap.same (H := H) written (List.forall_mem_singleton.mpr
          (taken_part stackFin
            (show Part (r 2 - 376#64, 32) (r 2 - 1048576#64, 1048592) by region)))).2.1
        rw [same4]
        exact grant.live)
      (few _ (List.getElem_mem lt))
      (by
        rw [hn]
        exact grant.fits)
      (by rw [hn]; exact writtenSince.owned (H.inside _ _ _ grant.live))
      (by rw [hn]; exact ownSrc.toShown) textLast
      (by rw [hn]; exact fresh.apart srcMm)
      ?q2 ?q10 ?q12 ?q14 ?q15 ?kept).mono fun out call => ⟨_, call⟩
    case q2 => rv_fact
    case q10 => rv_fact
    case q12 =>
      rv_fact
      rw [show r 2 + 18446744073709550972#64 = r 2 - 644#64 by
        rw [BitVec.sub_eq_add_neg]; rfl, loop.u25, loop.saved.mask, shifted, masked]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    case q14 => rw [hn]; rv_fact
    case q15 => rv_fact
    case kept => rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
