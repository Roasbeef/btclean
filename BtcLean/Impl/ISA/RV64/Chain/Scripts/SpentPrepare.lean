import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey

/-!
# The hashes of the transaction and the start of the script loop

The function has the list of spent outputs. It gives the list to `Init`, which moves it into the
data object. Then it compares the number of outputs with the number of inputs and starts its loop.

Checked claims:

* `leads_spentPrepare`: the function reaches its loop with the data object ready.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open CoreSha (saved)
open ShaReply (argument)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m mm : Memory}
  {outs : List (List UInt8 × Word)}

/-- The local vector of the function holds the outputs that the inputs spend. -/
structure SpentList (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (coins : List Coin)
    (b : Word) (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The vector starts at `b`. -/
  first : readLE m (r 2 - 632#64) 8 = b
  /-- It has one record of 40 bytes for each coin. -/
  last : readLE m (r 2 - 624#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- It has no more capacity. -/
  capacity : readLE m (r 2 - 616#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- The frame has the address of the object for a script check. -/
  check : readLE m (r 2 - 728#64) 8 = r 2 - 384#64
  /-- The records have the scripts in blocks of their own. -/
  spent : OutputsAt p H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The blocks are apart from the stack and from the data object. -/
  off : ∀ g ∈ outputRanges b outs, Apart (scriptStack r) g ∧ Apart (r 16, 296) g

/-- The function is at the head of its loop over the inputs, before the first input. -/
def AtFirst (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (flags : Flags)
    (place b : Word) (out : State) : Prop :=
  out.pc = coreRV64CheckInputScriptsBase + 534#64 ∧ out.regs 2 = r 2 - 752#64 ∧
    out.regs 18 = 0#64 ∧ out.regs 19 = r 10 ∧ out.regs 22 = r 16 ∧ out.regs 23 = r 14 ∧
    Keeps [3, 4] out.regs r ∧ out.regs 14 = 0#64 ∧ out.regs 9 = 0#64 ∧ out.regs 20 = 28#64 ∧
    out.regs 24 = b ∧ out.regs 25 = 0xffffffff#64 ∧ out.regs 26 = place + 200#64 ∧
    readLE out.mem (r 2 - 712#64) 8 = 0x0fffffffffffffff#64 ∧
    readLE out.mem (r 2 - 728#64) 8 = r 2 - 384#64 ∧
    ScriptSaved p lib cell r flags out.mem

set_option maxRecDepth 65536 in
/-- The function hashes the transaction and reaches its loop. -/
theorem leads_spentPrepare (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (init : PreparesData lib H m) (regs : ScriptRegs r u) (same : Frozen p m mm)
    (saved : ScriptSaved p lib cell r flags mm) (list : SpentList p H r coins b outs mm)
    (count : coins.length = tx.body.inputs.val.length) (fresh : Zeros mm (r 16) 296)
    (stackTaken : H.Owned mm (scriptStack r).1 (scriptStack r).2)
    (dataTaken : H.Owned mm (r 16) 296) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1972#64, u, mm⟩ fun out =>
      AtFirst p lib cell r flags K.place b out ∧
        ∃ hashed, Changes [(r 2 - 752#64 - 65536#64, 65536), (r 16, 296), (r 2 - 632#64, 24)]
            mm hashed ∧ Changes [(r 2 - 712#64, 8)] hashed out.mem ∧
          readLE out.mem (r 16 + 264#64) 8 = b ∧
          readLE out.mem (r 16 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE out.mem (r 16 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE out.mem (r 16 + 288#64) 1 = 1#64 ∧
            (UsesSegwit tx coins → SegwitHashes (r 16) tx.body out.mem) ∧
              (UsesTaproot tx coins →
                TaprootHashes (r 16) tx.body (coins.map (·.output)) out.mem) := by
  have stack := site.stack
  have code := saved.code .checkInputScripts
  have keep := saved.host.keep
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  have object := site.object.frozen same
  rv_run code
  have part (a : Word) (n : Nat) (h : Part (a, n) (scriptStack r)) : H.Owned mm a n :=
    taken_part stackTaken h
  have own : Owned p.readable p.writable 16 (r 2 - 752#64 - 65536#64, 65536) := by
    have := stack
    region
  have header : Owned p.readable p.writable 8 (r 2 - 632#64, 24) := by
    have := stack
    region
  have data := site.data
  have apart := site.own.2.1
  have below : Apart (r 2 - 752#64 - 65536#64, 65536) (r 16, 296) :=
    apart_parts apart (by region) (fun _ h => h)
  have headData : Apart (r 16, 296) (r 2 - 632#64, 24) :=
    (apart_parts apart (by region) (fun _ h => h) :
      Apart (r 2 - 632#64, 24) (r 16, 296)).symm
  have headStack : Apart (r 2 - 752#64 - 65536#64, 65536) (r 2 - 632#64, 24) := by
    region
  have rows : ∀ g ∈ outputRanges b outs, Apart (r 2 - 752#64 - 65536#64, 65536) g ∧
      Apart (r 16, 296) g ∧ Apart (r 2 - 632#64, 24) g := fun g mem => by
    have both := list.off g mem
    exact ⟨apart_parts both.1 (by region) (fun _ h => h), both.2,
      apart_parts both.1 (by region) (fun _ h => h)⟩
  have gaps : ((r 2 - 752#64 - 65536#64, 65536) :: (r 16, 296) :: (r 2 - 632#64, 24) ::
      outputRanges b outs).Pairwise Apart := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨fun g mem => (rows g mem).2.2, list.spent.gaps⟩⟩⟩
    · intro g mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      exacts [below, headStack, (rows g mem).1]
    · intro g mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      exacts [headData, (rows g mem).2.1]
  have sub : r 2 + 18446744073709550984#64 = r 2 - 632#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  refine leads_handed (init (cell := cell) (tx := tx) (coins := coins) (b := b) (outs := outs) same
    { host := ?host, link := ?link, stack := ?stack, stackTaken := ?stackTaken, data := ?data,
      dataTaken := ?dataTaken, fresh := ?fresh, object := ?object, fit := site.fit,
      header := ?header, headerTaken := ?headerTaken, first := ?first, last := ?last,
      capacity := ?capacity, count := count, spent := list.spent, scripts := list.scripts,
      amounts := list.amounts, unforced := ?unforced, gaps := ?gaps }) keep
    fun q fin top saved2 kept2 out same2 => ?after
  case host => exact saved.host
  case link => rv_side
  case stack => simp only [↓readPut]; exact own
  case stackTaken => simp only [↓readPut]; exact part _ _ (by region)
  case data => simp only [↓readPut]; exact data
  case dataTaken => simp only [↓readPut]; exact dataTaken
  case fresh => simp only [↓readPut]; exact fresh
  case object => simp only [↓readPut]; exact object
  case header => simp only [↓readPut, sub]; exact header
  case headerTaken => simp only [↓readPut, sub]; exact part _ _ (by region)
  case first => simp only [↓readPut, sub]; exact list.first
  case last =>
    simp only [↓readPut, sub]
    rw [show r 2 - 632#64 + 8#64 = r 2 - 624#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact list.last
  case capacity =>
    simp only [↓readPut, sub]
    rw [show r 2 - 632#64 + 16#64 = r 2 - 616#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact list.capacity
  case unforced => simp only [↓readPut]
  case gaps =>
    simp only [↓readPut, sub]
    exact gaps
  obtain ⟨changes, e264, e272, e280, e288, zeroHeader, segwit, taproot⟩ := out
  simp only [initRanges, ↓readPut, sub] at top saved2 kept2 changes e264 e272 e280 e288
  simp only [↓readPut, sub] at zeroHeader segwit taproot ⊢
  have callee : Apart (r 2 - 752#64 - 65536#64, 65536) (r 2 - 752#64, 752) := by region
  have saved' : ScriptSaved p lib cell r flags fin := by
    refine saved.copied same2 (changes_copy changes ?_) (changes_copy changes ?_)
      (changes_copy changes ?_) (changes_copy changes ?_) (changes_copy changes ?_) <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] <;>
      exact ⟨apart_parts callee (fun _ h => h) (by region),
        apart_parts site.own.2.1.symm (fun _ h => h) (by region), by region⟩
  have code' := saved'.code .checkInputScripts
  have object' : TxAt p (r 10) tx fin := TxAt.frozen object same2
  have zeroAt (o : Nat) (h : o + 8 ≤ 24) :
      readLE fin (r 2 - 632#64 + BitVec.ofNat 64 o) 8 = 0#64 := by
    have zeros : Zeros fin (r 2 - 632#64 + BitVec.ofNat 64 o) 8 := fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact zeroHeader (o + i) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [readLE_toNat _ _ (by decide), zeros.number]
    rfl
  have zero0 : readLE fin (r 2 - 632#64) 8 = 0#64 := by
    simpa using zeroAt 0 (by decide)
  have zero1 : readLE fin (r 2 - 624#64) 8 = 0#64 := by
    rw [show r 2 - 624#64 = r 2 - 632#64 + BitVec.ofNat 64 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact zeroAt 8 (by decide)
  obtain ⟨begin_, first, limitv, limit, -⟩ := object'.inputs.rows
  have headerIn := object'.inputs.header.shown
  rv_run code' 456
  rv_run code' 456
  have framed : Frozen p m fin := (same : Frozen p m mm).trans same2
  obtain ⟨⟨inputC, -, -⟩, ⟨outputC, -, -⟩, -⟩ := (site.inverses.frozen framed).words
  rv_run code' 534
  have words := (site.inverses.frozen framed).words
  have many := site.fit.many
  unfold largeLimit at many
  have cancel (a c : Word) : a + c - a = c := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have inputs :
      (begin_ + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) - begin_).sshiftRight 3 *
        readLE fin 9417776#64 8 = BitVec.ofNat 64 tx.body.inputs.val.length := by
    rw [cancel, words.1.2.2]
    exact count_rows (k := 13) (by decide) (by omega)
  have records : (b + BitVec.ofNat 64 (40 * coins.length) - b).sshiftRight 3 *
      readLE fin 9389240#64 8 = BitVec.ofNat 64 tx.body.inputs.val.length := by
    rw [cancel, words.2.1.2.2, count]
    exact count_rows (k := 5) (by decide) (by omega)
  rw [inputs, records, ite_eq_left rfl]
  rv_run code' 534
  have some := site.fit.some
  have more : begin_ + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) ≠ begin_ := fun h => by
    have zero : BitVec.ofNat 64 (104 * tx.body.inputs.val.length) = 0#64 := by
      rw [← cancel begin_ (BitVec.ofNat 64 _), h, BitVec.sub_self]
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact Nat.ne_of_gt (by omega : 0 < 104 * tx.body.inputs.val.length) this
  rw [ite_eq_right more]
  rv_run code' 534
  have refl : Changes [(r 2 - 712#64, 8)] fin fin := fun _ _ => rfl
  refine leads_pause (known := fun next => Changes [(r 2 - 712#64, 8)] fin next ∧
    readLE next (r 2 - 712#64) 8 = 0x0fffffffffffffff#64)
    ⟨by region, by rv_fact; decide⟩ ?_
  rintro next ⟨written, mask⟩
  have mine : Span p.writable (r 2 - 712#64) 8 :=
    span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
  have saved'' : ScriptSaved p lib cell r flags next :=
    saved'.copied (changes_frozen (p := p) written (List.forall_mem_singleton.mpr mine))
      (changes_copy written (List.forall_mem_singleton.mpr (by region)))
      (changes_copy written (List.forall_mem_singleton.mpr (by region)))
      (changes_copy written (List.forall_mem_singleton.mpr (by region)))
      (changes_copy written (List.forall_mem_singleton.mpr (by region)))
      (changes_copy written (List.forall_mem_singleton.mpr (by region)))
  have apartData : Apart (r 2 - 712#64, 8) (r 16, 296) :=
    apart_parts site.own.2.1 (by region) (fun _ h => h)
  have piece (o n : Nat) (fit : o + n ≤ 296) :
      Apart (r 2 - 712#64, 8) (r 16 + BitVec.ofNat 64 o, n) :=
    apart_parts apartData (fun _ h => h) (part_slice fit)
  have field (o n : Nat) (fit : o + n ≤ 296) :
      readLE next (r 16 + BitVec.ofNat 64 o) n = readLE fin (r 16 + BitVec.ofNat 64 o) n :=
    read_copied (changes_copy written (List.forall_mem_singleton.mpr (piece o n fit)))
  have digest (o : Nat) (fit : o + 32 ≤ 296) :
      argument next (r 16 + BitVec.ofNat 64 o) 32#64 =
        argument fin (r 16 + BitVec.ofNat 64 o) 32#64 :=
    written.argument (List.forall_mem_singleton.mpr (piece o 32 fit).reads)
  have check : readLE next (r 2 - 728#64) 8 = r 2 - 384#64 := by
    have clear : ∀ q ∈ [(r 2 - 752#64 - 65536#64, 65536), (r 16, 296), (r 2 - 632#64, 24)],
        Apart q (r 2 - 728#64, 8) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, apart_parts site.own.2.1.symm (fun _ h => h) (by region), by region⟩
    exact (read_copied (changes_copy written (List.forall_mem_singleton.mpr (by region)))).trans
      ((read_copied (changes_copy changes clear)).trans list.check)
  have d0 : argument next (r 16) 32#64 = argument fin (r 16) 32#64 := by
    simpa using digest 0 (by decide)
  refine .done ⟨⟨rfl, by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_fact,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_fact,
    by dsimp only; rv_fact, by dsimp only; rv_fact; rfl, ?_, mask, check, saved''⟩, fin, changes,
    written, (field 264 8 (by decide)).trans e264, (field 272 8 (by decide)).trans e272,
    (field 280 8 (by decide)).trans e280, (field 288 1 (by decide)).trans e288,
    fun uses => ?_, fun uses => ?_⟩
  · dsimp only
    rw [show r 2 + 18446744073709550880#64 = r 2 - 736#64 by
      rw [BitVec.sub_eq_add_neg]; rfl]
    have := saved.place
    rw [← site.place]
    rv_fact
  · obtain ⟨one, two, three, four⟩ := segwit uses
    exact ⟨(field 257 1 (by decide)).trans one, (digest 161 (by decide)).trans two,
      (digest 193 (by decide)).trans three, (digest 225 (by decide)).trans four⟩
  · have hashes := taproot uses
    refine ⟨(field 160 1 (by decide)).trans hashes.1, d0.trans hashes.2.1,
      (digest 32 (by decide)).trans hashes.2.2.1, (digest 64 (by decide)).trans hashes.2.2.2.1,
      (digest 96 (by decide)).trans hashes.2.2.2.2.1,
      (digest 128 (by decide)).trans hashes.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Chain
