import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBase
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Function
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptCacheRules
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptChecks
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptHit
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptLookup
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRefuse
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptReturn
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptStore
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentLoop
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentPrepare

/-!
# `CheckInputScripts` decides the rule

The function returns true when the scripts of all inputs pass and false with a reason when one does
not. The proof joins the parts of the function. A hit in the script cache returns at once.
Otherwise the function collects the spent outputs, hashes the transaction and checks one input
after the other.

The check of one input, the insert into the script cache, the message of a script error and the
facts about the script cache are assumptions.

Checked claims:

* `leads_checkInputScripts`: from the entry, the machine code meets the contract `ScriptBack`.
* `checksScripts`: the contract that `ConnectBlock` uses holds under these assumptions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (InputScriptsPass)
open BtcLean.Script (Flags scriptCheck)
open BtcLean.Impl.ISA.Core.Sha (Buffered)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r : Nat → Word} {cell : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m m₀ : Memory}
  {secret : List UInt8} {cost : Tx → List Coin → Nat → Nat}

/-- The room that the function needs: the vector of the spent outputs, one view call for each
coin, the checks of the scripts and the message of a refusal. -/
def scriptsRoom (V : CoinView p H) (coins : List Coin) (cost : Nat → Nat) : Nat :=
  units (40 * coins.length) + coins.length * (V.cost + 1) + scriptCost cost coins.length + 11

set_option maxRecDepth 65536 in
/-- `CheckInputScripts` meets its contract. -/
theorem leads_checkInputScripts (heaps : lib.Covers (heapLibrary H))
    (hashes : lib.Covers (CoreSha.library p)) (compares : lib.Covers (compareLibrary p))
    (atomics : lib.Covers (AtomicByte.library p)) (texts : lib.Covers (textLibrary p))
    (messages : lib.Covers (messageLibrary H)) (host : Host p lib cell m₀)
    (connect : Linked p CoreConnectRV64.image m₀) (codes : Linked p CoreInitRV64.image m₀)
    (hasher : Linked p hasherImage m₀) (blocks : Linked p CoreBlockRV64.image m₀)
    (mark : Linked p markImage m₀) (blank : TextAt p 0xae12e8#64 0 m₀)
    (access : AccessesCoins V lib m₀)
    (short : ∀ {v coins F m}, V.holds v coins F m → ShortCoins coins)
    (check : RunsCheck lib K flags cost m₀) (insert : RunsInsert lib K flags m₀)
    (rules : ScriptCacheRules K flags m₀ secret)
    (budget : ∀ tx coins, K.covers tx coins →
      scriptsRoom V coins (cost tx coins) ≤ K.need tx coins)
    (same : Frozen p m₀ m) (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase, r, m⟩
      (ScriptBack V K r flags tx utxos coins F m) := by
  have stack := site.stack
  have stackTaken : H.Owned m (r 2 - 1048576#64) 1048592 := site.taken _ List.mem_cons_self
  have stateTaken : H.Owned m (r 11) 72 := site.taken (r 11, 72) (.tail _ (.head _))
  have dataTaken : H.Owned m (r 16) 296 := site.taken (r 16, 296) (.tail _ (.tail _ (.head _)))
  have inRanges {q : Word × Nat} (mem : q ∈ K.ranges) : q ∈ scriptRanges K r :=
    .tail _ (.tail _ (.tail _ mem))
  have kGap : ∀ q ∈ K.ranges, Apart q (scriptStack r) := fun q mem => (site.gaps q mem).1
  have found := site.found
  rw [Tx.inputCoins?, ite_eq_right site.plain, Tx.spentCoins?_eq_some_iff] at found
  have count : coins.length = tx.body.inputs.val.length := found.length_eq.symm
  have some : 0 < coins.length := count ▸ site.fit.some
  have few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit := by
    intro c mem
    obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨coin, known, look⟩ := found_coin site.found site.plain (count ▸ lt)
    rw [List.getElem?_eq_getElem lt] at known
    obtain rfl := Option.some.inj known
    exact short site.view _ _ look
  have most : scriptsRoom V coins (cost tx coins) ≤ K.need tx coins :=
    budget tx coins site.covers
  unfold scriptsRoom at most
  have fits : units (40 * coins.length) + coins.length * (V.cost + 1) ≤ K.need tx coins := by
    omega
  have below : H.Owned m (r 2 - 4848#64) 4848 :=
    taken_part stackTaken (show Part (r 2 - 4848#64, 4848) (scriptStack r) by region)
  have early {heap : Memory} (changes : Changes [(r 2 - 4848#64, 4848)] m heap) :
      Since H [] [(r 2 - 4848#64, 4848)] 0 m heap ∧ Frozen p m heap :=
    ⟨Since.changes changes (List.forall_mem_singleton.mpr below),
      changes_frozen (p := p) changes (List.forall_mem_singleton.mpr
        (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))⟩
  have held : Buffered m K.place secret := rules.hasher same site.caches
  obtain ⟨table, marks, entries, cache, ⟨inside, insideMem, marksIn⟩, hitKeeps, hitPass⟩ :=
    rules.table (r := r) same site.caches kGap
  have object : Shown p.readable 8 (K.place, 104) := by
    have := cache.object
    region
  have clear : Apart (scriptStack r) (K.place, 104) :=
    cache.apart.mono_right (show Part (K.place, 104) (K.place, 144) by region)
  refine (leads_scriptStart site (host.frozen same) (connect.frozen same)).bind ?_
  rintro ⟨pc, u1, m1⟩ ⟨at1, regs1, changes1, saved1⟩
  dsimp only at at1 regs1 changes1 saved1
  subst at1
  refine (leads_scriptKey site hashes (hasher.frozen same) held rules.short object clear regs1
    changes1 saved1).bind ?_
  rintro ⟨pc, u2, m2⟩ ⟨at2, regs2, frame2, changes2, saved2, key2⟩
  dsimp only at at2 regs2 frame2 changes2 saved2 key2
  subst at2
  have long : (scriptKey secret tx flags).length = 32 := BtcLean.Sha256.sha256_length _
  refine (leads_scriptLookup site compares cache long regs2 frame2 changes2 saved2 key2).bind ?_
  rintro ⟨pc, u3, m3⟩ ⟨regs3, changes3, saved3, key3, check3, miss | hit⟩
  swap
  · dsimp only at hit regs3 changes3 saved3 key3 check3
    obtain ⟨at3, member, i, lt, slot⟩ := hit
    subst at3
    refine (leads_scriptHit site atomics (mark.frozen same) cache lt slot regs3 changes3
      saved3).bind ?_
    rintro ⟨pc, u4, m4⟩ ⟨at4, sp, result, kept, changes4, saved4⟩
    dsimp only at at4 sp result kept changes4 saved4
    subst at4
    have marksTaken : H.Owned m marks ((entries.length + 7) / 8) :=
      taken_part (site.taken inside (inRanges insideMem)) marksIn
    have step : Since H [] [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] 0 m m4 :=
      Since.changes changes4 (List.forall_mem_cons.mpr
        ⟨below, List.forall_mem_singleton.mpr marksTaken⟩)
    have frozen : Frozen p m m4 := changes_frozen (p := p) changes4 (List.forall_mem_cons.mpr
      ⟨span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write,
        List.forall_mem_singleton.mpr cache.marked⟩)
    have parts : ∀ q ∈ [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)],
        ∃ t ∈ scriptRanges K r, Part q t :=
      List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_cons_self, show Part (r 2 - 4848#64, 4848) (scriptStack r) by region⟩,
          List.forall_mem_singleton.mpr ⟨inside, inRanges insideMem, marksIn⟩⟩
    have away : ∀ q ∈ ([] : List (Word × Nat)) ++
        [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)], ∀ f ∈ F, Apart q f := by
      intro q mem f old
      obtain ⟨t, inT, part⟩ := parts q mem
      exact ((site.off t inT f old).mono_right part).symm
    have through := (step.through (F := F) (R := V.room (r 12)) (by simp) (by simp)
      (V.room_after site.view step frozen (by simp) away)).parts parts
    have copy {a : Word} {n : Nat} (gap : ∀ q ∈
        [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)], Apart q (a, n)) :
        Copy m m4 a a n := changes_copy changes4 gap
    have marksApart {a : Word} {n : Nat} (part : Part (a, n) (r 11, 72) ∨ Part (a, n) (r 16, 296)) :
        ∀ q ∈ [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)], Apart q (a, n) := by
      have gaps := site.gaps inside insideMem
      refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
      · have deep : Part (r 2 - 4848#64, 4848) (scriptStack r) := by region
        rcases part with part | part
        · exact (site.own.1.mono deep).mono_right part
        · exact (site.own.2.1.mono deep).mono_right part
      · rcases part with part | part
        · exact (gaps.2.1.mono marksIn).mono_right part
        · exact (gaps.2.2.mono marksIn).mono_right part
    have dataCopy : Copy m m4 (r 16) (r 16) 296 := copy (marksApart (.inr .refl))
    have zero (o : Nat) (fit : o + 8 ≤ 296) : readLE m4 (r 16 + BitVec.ofNat 64 o) 8 = 0#64 := by
      have zeros : Zeros m4 (r 16 + BitVec.ofNat 64 o) 8 := fun j small => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (dataCopy (o + j) (by omega)).trans (site.zeros (o + j) (by omega))
      apply BitVec.eq_of_toNat_eq
      rw [readLE_toNat _ _ (by decide), zeros.number]
      rfl
    refine leads_scriptReturn site saved4 sp result kept
      (step.keeps.parts fun q mem => ?_) fun q q10 => ?_
    · obtain ⟨t, inT, part⟩ := parts q mem
      exact ⟨t, List.mem_append_right _ inT, part⟩
    refine ⟨through.less (fun _ k => V.room_less k) (Nat.zero_le _), F, [], Spread.refl,
      V.after site.view step frozen (by simp) away, hitKeeps m4 frozen changes4, ?_,
      fun g mem => absurd mem List.not_mem_nil,
      .inl ⟨q10, hitPass tx coins site.covers member, ?_⟩⟩
    · refine .inl ⟨rfl, zero 264 (by decide), ?_, ?_⟩
      · rw [show r 16 + 264#64 + 8#64 = r 16 + BitVec.ofNat 64 272 by
          rw [BitVec.add_assoc]; rfl]
        exact zero 272 (by decide)
      · rw [show r 16 + 264#64 + 16#64 = r 16 + BitVec.ofNat 64 280 by
          rw [BitVec.add_assoc]; rfl]
        exact zero 280 (by decide)
    · exact site.state.copied (copy (marksApart (.inl .refl))) (step.owned stateTaken)
  · dsimp only at miss regs3 changes3 saved3 key3 check3
    subst miss
    obtain ⟨one, frozen3⟩ := early changes3
    have stackApart : ∀ q ∈ ([] : List (Word × Nat)) ++ [(r 2 - 4848#64, 4848)],
        ∀ f ∈ F, Apart q f := by
      rw [List.nil_append]
      refine List.forall_mem_singleton.mpr fun f old => ?_
      exact ((site.off _ List.mem_cons_self f old).mono_right
        (show Part (r 2 - 4848#64, 4848) (scriptStack r) by region)).symm
    obtain ⟨k, all⟩ := site.room
    have reserve : ∃ k, H.room m3 (k + units (40 * tx.body.inputs.val.length)) := by
      have now := V.room_heap (V.room_after site.view one frozen3 (by simp) stackApart
        (k + K.need tx coins) all)
      refine ⟨k + (K.need tx coins - units (40 * coins.length)), ?_⟩
      rw [← count, show k + (K.need tx coins - units (40 * coins.length)) +
        units (40 * coins.length) = k + K.need tx coins by omega]
      exact now
    refine (leads_spentReserve site heaps regs3 changes3 saved3 check3 reserve).bind ?_
    rintro ⟨pc, u4, m4⟩ ⟨b, begin_, reserved⟩
    rw [← count] at reserved
    refine (leads_spentLoop site (access.frozen same) heaps few fits count changes3
      reserved).bind ?_
    rintro ⟨pc, u5, m5⟩ ⟨at5, key5, outs, F', fill⟩
    dsimp only at at5 key5 fill
    subst at5
    have list := fill.list site count
    have stack5 : H.Owned m5 (r 2 - 1048576#64) 1048592 :=
      fill.since.owned stackTaken (site.off _ List.mem_cons_self)
    have data5 : H.Owned m5 (r 16) 296 :=
      fill.since.owned dataTaken (site.off (r 16, 296) (.tail _ (.tail _ (.head _))))
    have fillCopy {a : Word} {n : Nat} (own : H.Owned m a n) (off : ∀ f ∈ F, Apart f (a, n))
        (gap : Apart (scriptStack r) (a, n)) : Copy m m5 a a n :=
      fill.since.copy own (List.forall_mem_append.mpr ⟨off, List.forall_mem_singleton.mpr gap⟩)
    have zeros5 : Zeros m5 (r 16) 296 := fun j small =>
      (fillCopy dataTaken (site.off (r 16, 296) (.tail _ (.tail _ (.head _)))) site.own.2.1 j
        small).trans (site.zeros j small)
    have init : PreparesData lib H m :=
      preparesData (codes.frozen same) (hasher.frozen same) hashes site.inverses
    refine (leads_spentPrepare site init fill.regs fill.same fill.saved list count zeros5 stack5
      data5).bind ?_
    rintro ⟨pc, u6, m6⟩ ⟨first, hashed, changes5, written, e264, e272, e280, e288, segwit,
      taproot⟩
    obtain ⟨at6, sp6, q18, q19, q22, q23, kept6, q14, q9, q20, q24, q25, q26, mask6, check6,
      saved6⟩ := first
    dsimp only at at6 sp6 q18 q19 q22 q23 kept6 q14 q9 q20 q24 q25 q26 mask6 check6 saved6
    dsimp only at written e264 e272 e280 e288 segwit taproot
    subst at6
    have both : Changes [scriptStack r, (r 16, 296)] m5 m6 := by
      have first : Changes [scriptStack r, (r 16, 296)] m5 hashed := by region
      have second : Changes [scriptStack r, (r 16, 296)] hashed m6 := by region
      exact first.trans second
    have prep : Since H [] [scriptStack r, (r 16, 296)] 0 m5 m6 :=
      Since.changes both (List.forall_mem_cons.mpr
        ⟨stack5, List.forall_mem_singleton.mpr data5⟩)
    have frozen56 : Frozen p m5 m6 := changes_frozen (p := p) both (List.forall_mem_cons.mpr
      ⟨span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write,
        List.forall_mem_singleton.mpr site.data.write⟩)
    have frozen6 : Frozen p m m6 := fill.same.trans frozen56
    have key6 : Copy m5 m6 (r 2 - 608#64) (r 2 - 608#64) 32 := by
      refine fun o lt => (changes_copy written (List.forall_mem_singleton.mpr (by region)) o
        lt).trans (changes_copy changes5 ?_ o lt)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, apart_parts site.own.2.1.symm (fun _ h => h) (by region), by region⟩
    -- The vector and the scripts are apart from every range of the caller.
    have clearOf {q : Word × Nat} (own : H.Owned m q.1 q.2) (off : ∀ f ∈ F, Apart f q) :
        ∀ g ∈ outputRanges b outs, Apart q g := by
      intro g mem
      rw [outputRanges, fill.count] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (fill.early.apart own).symm
      · exact ((fill.blocks g mem).2.1.apart own off).symm
    have cachesCopy {q : Word × Nat} (mem : q ∈ K.ranges) : Copy m m6 q.1 q.1 q.2 := by
      have own := site.taken q (inRanges mem)
      have off := site.off q (inRanges mem)
      intro o lt
      refine (prep.copy (fill.since.owned own off) (List.forall_mem_cons.mpr
        ⟨(kGap q mem).symm, List.forall_mem_singleton.mpr (site.gaps q mem).2.2.symm⟩) o lt).trans
        (fillCopy own off (kGap q mem).symm o lt)
    have caches6 : K.holds m6 := K.after site.caches frozen6 fun q mem => cachesCopy mem
    have vector5 : H.Owned m5 b (40 * coins.length) := fill.taken
    have vectorGap : ∀ s ∈ [scriptStack r, (r 16, 296)], Apart s (b, 40 * coins.length) := by
      have head : (b, 40 * coins.length) ∈ outputRanges b outs := by
        rw [outputRanges, fill.count]
        exact List.mem_cons_self
      exact List.forall_mem_cons.mpr ⟨(list.off _ head).1,
        List.forall_mem_singleton.mpr (list.off _ head).2⟩
    have spent6 : OutputsAt p H b outs m6 :=
      list.spent.through (prep.plain (F := [])) fun g mem q inT => by
        rcases (by simpa using inT : q = scriptStack r ∨ q = (r 16, 296)) with rfl | rfl
        exacts [(list.off g mem).1, (list.off g mem).2]
    have ready : HashedData p H (r 16) tx coins b outs m6 := by
      refine ⟨e264, e272, e288, spent6, list.scripts, fun j lt => ?_, segwit, taproot⟩
      have part : Part (b + BitVec.ofNat 64 (40 * j), 8) (b, 40 * coins.length) :=
        part_slice (by omega)
      exact (read_copied (prep.copy (taken_part vector5 part) fun s mem =>
        (vectorGap s mem).mono_right part)).trans (list.amounts j lt)
    have taken6 : ∀ q ∈ (r 16, 296) :: runRanges K r, H.Owned m6 q.1 q.2 := by
      refine List.forall_mem_cons.mpr ⟨prep.owned data5,
        List.forall_mem_cons.mpr ⟨prep.owned stack5, fun q mem => ?_⟩⟩
      exact prep.owned (fill.since.owned (site.taken q (inRanges mem)) (site.off q (inRanges mem)))
    have dataGap : ∀ q ∈ runRanges K r, Apart q (r 16, 296) :=
      List.forall_mem_cons.mpr ⟨site.own.2.1, fun q mem => (site.gaps q mem).2.2⟩
    have run : ScriptRun p H K r tx coins b outs m m6 := by
      refine ⟨frozen6, count, ready, caches6, taken6, fun g mem q inR => ?_, dataGap⟩
      rcases List.mem_cons.mp inR with rfl | inR
      · exact (list.off g mem).2
      rcases List.mem_cons.mp inR with rfl | inR
      · exact (list.off g mem).1
      exact clearOf (site.taken q (inRanges inR)) (site.off q (inRanges inR)) g mem
    have spentAt (mz : Memory) (data : Copy m6 mz (r 16) (r 16) 296)
        (spent : OutputsAt p H b outs mz) :
        SpentOutputs p H (r 16 + 264#64) (outputRanges b outs) mz := by
      have length : outs.length = coins.length := fill.count
      have word (o : Nat) (fit : o + 8 ≤ 296) :
          readLE mz (r 16 + BitVec.ofNat 64 o) 8 = readLE m6 (r 16 + BitVec.ofNat 64 o) 8 := by
        refine read_copied fun j lt => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact data (o + j) (by omega)
      refine .inr ⟨b, outs, rfl, (word 264 (by decide)).trans e264, ?_, ?_, spent⟩
      · rw [show r 16 + 264#64 + 8#64 = r 16 + BitVec.ofNat 64 272 by
          rw [BitVec.add_assoc]; rfl, length]
        exact (word 272 (by decide)).trans e272
      · rw [show r 16 + 264#64 + 16#64 = r 16 + BitVec.ofNat 64 280 by
          rw [BitVec.add_assoc]; rfl, length]
        exact (word 280 (by decide)).trans e280
    have loop : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) m6 0 u6 m6 :=
      { u2 := sp6, u18 := q18, u19 := q19, u20 := q20, u22 := q22, u23 := q23, u25 := q25,
        u26 := q26, kept := kept6, mask := mask6, check := check6, key := fun _ _ => rfl,
        saved := saved6, same := fun _ _ => rfl, since := Since.refl, caches := caches6,
        good := fun _ h => absurd h (Nat.not_lt_zero _) }
    -- The room before the loop.
    have room6 : H.room m6 (k + (K.need tx coins -
        (units (40 * coins.length) + coins.length * (V.cost + 1)))) := by
      refine prep.room _ (V.room_heap (fill.since.room _ ?_))
      rw [Nat.add_zero,
        show k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1))) +
        (units (40 * coins.length) + coins.length * (V.cost + 1)) = k + K.need tx coins by omega]
      exact all
    have loopRoom : ∃ k, H.room m6 (k + scriptCost (cost tx coins) coins.length) := by
      refine ⟨k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1) +
        scriptCost (cost tx coins) coins.length)), ?_⟩
      rw [show k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1) +
        scriptCost (cost tx coins) coins.length)) + scriptCost (cost tx coins) coins.length =
          k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1))) by
        omega]
      exact room6
    refine (leads_scriptChecks site run check (same.trans frozen6) heaps loop some few loopRoom
      q9 q14 q24).bind ?_
    -- What the steps up to the loop change.
    have viewApart : ∀ q ∈ scriptRanges K r, ∀ f ∈ F', Apart f q := fun q mem =>
      fill.spread.apart (site.taken q mem) (site.off q mem)
    have off6 : ∀ q ∈ scriptRanges K r, ∀ f ∈ F', Apart q f := fun q mem f new =>
      (viewApart q mem f new).symm
    have keyText (mz : Memory) (later : Copy m6 mz (r 2 - 608#64) (r 2 - 608#64) 32) :
        Spells (r 2 - 608#64) (scriptKey secret tx flags) mz :=
      key3.copied (long.symm ▸ fun o lt =>
        (later o lt).trans ((key6 o lt).trans (key5 o lt)))
    -- The changes after the fill loop, with all that the view and the reason need.
    have finish {d : Nat} {mz : Memory}
        (later : Since H [] (scriptRanges K r) d m5 mz) (frozen : Frozen p m5 mz)
        (less : units (40 * coins.length) + coins.length * (V.cost + 1) + d ≤ K.need tx coins) :
        Through H (V.room (r 12)) F (scriptRanges K r) (K.need tx coins) m mz ∧
          V.holds (r 12) utxos F' mz ∧
            (∀ g ∈ outputRanges b outs,
              Gained H m F g ∧ H.Owned mz g.1 g.2 ∧ ∀ f ∈ F', Apart f g) := by
      have apart : ∀ q ∈ ([] : List (Word × Nat)) ++ scriptRanges K r, ∀ f ∈ F', Apart q f := by
        simpa only [List.nil_append] using off6
      have beside := later.beside (F := F') (R := V.room (r 12))
        (V.room_after fill.view later frozen (by simp) apart)
      have before := fill.since.parts (T := scriptRanges K r)
        (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩)
      have all := before.join beside fill.spread fun q mem =>
        .inl ⟨q, List.mem_append_right _ mem, .refl⟩
      refine ⟨all.less (fun _ k => V.room_less k) less,
        V.after fill.view later frozen (by simp) apart, fun g mem => ?_⟩
      rw [outputRanges, fill.count] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨fill.early.gained, later.owned vector5, fill.off⟩
      · obtain ⟨-, gained, own, off⟩ := fill.blocks g mem
        exact ⟨gained, later.owned own, off⟩
    have toRun : ∀ q ∈ runRanges K r, ∃ t ∈ scriptRanges K r, Part q t := by
      refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, fun q mem => ?_⟩
      exact ⟨q, inRanges mem, .refl⟩
    have prep' : Since H [] (scriptRanges K r) 0 m5 m6 := prep.parts
      (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
        List.forall_mem_singleton.mpr ⟨(r 16, 296), .tail _ (.tail _ (.head _)), .refl⟩⟩)
    rintro ⟨pc, u7, m7⟩ (⟨i, lt, failed⟩ | ⟨at7, loop7⟩)
    · have stateCopy : Copy m m6 (r 11) (r 11) 72 := fun o small =>
        (prep.copy (fill.since.owned stateTaken
          (site.off (r 11, 72) (.tail _ (.head _)))) (List.forall_mem_cons.mpr
            ⟨site.own.1, List.forall_mem_singleton.mpr site.own.2.2.symm⟩) o small).trans
          (fillCopy stateTaken (site.off (r 11, 72) (.tail _ (.head _))) site.own.1 o small)
      have state6 : EmptyState p H (r 11) m6 :=
        site.state.copied stateCopy (prep.owned (fill.since.owned stateTaken
          (site.off (r 11, 72) (.tail _ (.head _)))))
      have takenState : ∀ q ∈ (r 11, 72) :: runRanges K r, H.Owned m6 q.1 q.2 :=
        List.forall_mem_cons.mpr ⟨state6.fresh.taken, fun q mem =>
          taken6 q (.tail _ mem)⟩
      have most7 : scriptCost (cost tx coins) (i + 1) ≤
          scriptCost (cost tx coins) coins.length := scriptCost_mono _ lt
      have messageRoom : ∃ k, H.room m7 (k + 11) := by
        refine ⟨k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1) +
          scriptCost (cost tx coins) (i + 1) + 11)), failed.since.room _ ?_⟩
        rw [show k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1) +
          scriptCost (cost tx coins) (i + 1) + 11)) + 11 + scriptCost (cost tx coins) (i + 1) =
            k + (K.need tx coins - (units (40 * coins.length) + coins.length * (V.cost + 1)))
          by omega]
        exact room6
      refine (leads_scriptRefuse site heaps texts messages (blocks.frozen (same.trans frozen6))
        (blank.frozen (same.trans frozen6)) state6 takenState failed messageRoom).bind ?_
      rintro ⟨pc, u8, m8⟩ refused
      have at8 := refused.pc
      dsimp only at at8
      subst at8
      have toState : ∀ q ∈ (r 11, 72) :: runRanges K r, ∃ t ∈ scriptRanges K r, Part q t :=
        List.forall_mem_cons.mpr ⟨⟨(r 11, 72), .tail _ (.head _), .refl⟩, toRun⟩
      have after := refused.since.parts toState
      have later : Since H [] (scriptRanges K r)
          (0 + (scriptCost (cost tx coins) (i + 1) + 11)) m5 m8 :=
        prep'.trans after (by simp) fun q mem => .inl ⟨q, mem, .refl⟩
      obtain ⟨through, view, blocksAt⟩ := finish later (frozen56.trans refused.same) (by omega)
      refine leads_scriptReturn site refused.saved refused.sp refused.result
        (fun j mem => (refused.regs j mem).trans (kept6 j mem)) through.keeps fun q q10 => ?_
      have fails : ¬InputScriptsPass (scriptCheck flags) coins tx := fun pass => by
        have := pass i (count ▸ lt)
        rw [failed.fails] at this
        exact Bool.false_ne_true this
      have data8 : Copy m6 m8 (r 16) (r 16) 296 := refused.since.copy (prep.owned data5)
        (List.forall_mem_cons.mpr ⟨site.own.2.2, dataGap⟩)
      have spent8 : OutputsAt p H b outs m8 :=
        spent6.through (refused.since.plain (F := [])) fun g mem q inside => by
          rcases List.mem_cons.mp (by simpa only [List.nil_append] using inside) with rfl | inR
          · exact clearOf stateTaken (site.off (r 11, 72) (.tail _ (.head _))) g mem
          · exact run.apart g mem q (.tail _ inR)
      refine ⟨through, F', outputRanges b outs, fill.spread, view, refused.caches,
        spentAt m8 data8 spent8, blocksAt, .inr ⟨q10, fails, m6, fun x own out =>
          prep.used x (fill.since.used x own out) (by simp [Outside]), ?_⟩⟩
      obtain ⟨mode, taken, n, c, bs, cs, reason, message, small1, small2, fresh, cross⟩ :=
        refused.refused
      refine ⟨mode, taken, n, c, bs, cs, reason, message, small1, small2, fun q mem => ?_, cross⟩
      have unused := (fresh q mem).1
      refine ⟨unused, fun f inF => ?_⟩
      rcases List.mem_append.mp inF with inF | inF
      · exact (unused.apart (V.taken (V.after fill.view prep' frozen56 (by simp)
          (by simpa only [List.nil_append] using off6)) f inF)).symm
      · have own6 : H.Owned m6 f.1 f.2 := by
          rw [outputRanges, fill.count] at inF
          rcases List.mem_cons.mp inF with rfl | inF
          · exact prep.owned vector5
          · exact prep.owned (fill.blocks f inF).2.2.1
        exact (unused.apart own6).symm
    · dsimp only at at7 loop7
      subst at7
      have pass : InputScriptsPass (scriptCheck flags) coins tx := fun i lt =>
        loop7.good i (count.symm ▸ lt)
      have hasher7 : Buffered m7 K.place secret :=
        rules.hasher (same.trans (frozen6.trans loop7.same)) loop7.caches
      have stack7 : H.Owned m7 (r 2 - 1048576#64) 1048592 :=
        loop7.since.owned (prep.owned stack5)
      have caches7 : ∀ q ∈ K.ranges, H.Owned m7 q.1 q.2 := fun q mem =>
        loop7.since.owned (taken6 q (.tail _ (.tail _ mem)))
      refine (leads_scriptStore site insert (same.trans frozen6) loop7 hasher7
        (keyText m7 loop7.key) pass clear stack7 caches7).bind ?_
      rintro ⟨pc, u8, m8⟩ ⟨at8, sp8, result, kept8, saved8, frozen78, since78, caches8⟩
      dsimp only at at8 sp8 result kept8 saved8 frozen78 since78 caches8
      subst at8
      have runs : Since H [] (runRanges K r)
          (scriptCost (cost tx coins) coins.length + 0) m6 m8 :=
        loop7.since.trans since78 (by simp) fun q mem => .inl ⟨q, mem, .refl⟩
      have later : Since H [] (scriptRanges K r)
          (0 + (scriptCost (cost tx coins) coins.length + 0)) m5 m8 :=
        prep'.trans (runs.parts toRun) (by simp) fun q mem => .inl ⟨q, mem, .refl⟩
      obtain ⟨through, view, blocksAt⟩ := finish later
        (frozen56.trans (loop7.same.trans frozen78)) (by omega)
      refine leads_scriptReturn site saved8 sp8 result kept8 through.keeps fun q q10 => ?_
      have data8 : Copy m6 m8 (r 16) (r 16) 296 := runs.copy (prep.owned data5) dataGap
      refine ⟨through, F', outputRanges b outs, fill.spread, view, caches8,
        spentAt m8 data8 (run.ready_after runs).spent, blocksAt, .inl ⟨q10, pass, ?_⟩⟩
      have stateCopy : Copy m m8 (r 11) (r 11) 72 := by
        have own5 := fill.since.owned stateTaken (site.off (r 11, 72) (.tail _ (.head _)))
        intro o small
        refine (runs.copy (prep.owned own5) (List.forall_mem_cons.mpr
          ⟨site.own.1, fun q mem => (site.gaps q mem).2.1⟩) o small).trans ?_
        refine (prep.copy own5 (List.forall_mem_cons.mpr
          ⟨site.own.1, List.forall_mem_singleton.mpr site.own.2.2.symm⟩) o small).trans ?_
        exact fillCopy stateTaken (site.off (r 11, 72) (.tail _ (.head _))) site.own.1 o small
      exact site.state.copied stateCopy (through.owned stateTaken
        (site.off (r 11, 72) (.tail _ (.head _))))

/-- The contract that `ConnectBlock` uses for `CheckInputScripts` holds. -/
theorem checksScripts (heaps : lib.Covers (heapLibrary H))
    (hashes : lib.Covers (CoreSha.library p)) (compares : lib.Covers (compareLibrary p))
    (atomics : lib.Covers (AtomicByte.library p)) (texts : lib.Covers (textLibrary p))
    (messages : lib.Covers (messageLibrary H)) (host : Host p lib cell m₀)
    (connect : Linked p CoreConnectRV64.image m₀) (codes : Linked p CoreInitRV64.image m₀)
    (hasher : Linked p hasherImage m₀) (blocks : Linked p CoreBlockRV64.image m₀)
    (mark : Linked p markImage m₀) (blank : TextAt p 0xae12e8#64 0 m₀)
    (access : AccessesCoins V lib m₀)
    (short : ∀ {v coins F m}, V.holds v coins F m → ShortCoins coins)
    (check : RunsCheck lib K flags cost m₀) (insert : RunsInsert lib K flags m₀)
    (rules : ScriptCacheRules K flags m₀ secret)
    (budget : ∀ tx coins, K.covers tx coins →
      scriptsRoom V coins (cost tx coins) ≤ K.need tx coins) :
    ChecksScripts V K lib flags m₀ := fun same site =>
  leads_checkInputScripts heaps hashes compares atomics texts messages host connect codes hasher
    blocks mark blank access short check insert rules budget same site

end BtcLean.Impl.ISA.RV64.Chain
