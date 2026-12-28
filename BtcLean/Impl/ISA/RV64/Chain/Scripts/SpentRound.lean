import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashNext
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentFill
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentScript
import BtcLean.Impl.ISA.RV64.Parse.MadeRows

/-!
# One round of the loop that fills the spent outputs

The function asks the view for the coin of the next input. It copies the output of the coin into
the next record of the vector.

Checked claims:

* `leads_spentRound`: a round adds the output of one input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b begin_ : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F F' : List (Word × Nat)} {m mm : Memory} {j : Nat}
  {outs : List (List UInt8 × Word)}

/-- A record before the last one does not end the block. -/
private theorem record_before {b : Word} {j n : Nat} (lt : j < n) (many : 40 * n < 2 ^ 64) :
    b + BitVec.ofNat 64 (40 * j) ≠ b + BitVec.ofNat 64 (40 * n) := fun eq => by
  have less : 40 * j < 40 * n := Nat.mul_lt_mul_of_pos_left lt (by decide)
  have := congrArg (fun x => (x - b).toNat) eq
  simp only [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (Nat.lt_trans less many), Nat.mod_eq_of_lt many] at this
  exact Nat.ne_of_lt less this

set_option maxRecDepth 65536 in
/-- A round adds the output of one input to the vector. The loop goes on with the next input, or
goes to the hashes after the last one. -/
theorem leads_spentRound (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (access : AccessesCoins V lib m) (heaps : lib.Covers (heapLibrary H))
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (budget : units (40 * coins.length) + coins.length * (V.cost + 1) ≤ K.need tx coins)
    (start : readLE m (r 10) 8 = begin_) (lt : j < coins.length)
    (now : SpentFill p lib H V cell r flags utxos coins F m b begin_ j outs F' u mm) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1802#64, u, mm⟩ fun out =>
      ∃ o F'', SpentFill p lib H V cell r flags utxos coins F m b begin_ (j + 1) (outs ++ [o]) F''
          out.regs out.mem ∧
        (out.pc = if j + 1 = coins.length then coreRV64CheckInputScriptsBase + 1972#64
          else coreRV64CheckInputScriptsBase + 1802#64) ∧
        Copy mm out.mem (r 2 - 608#64) (r 2 - 608#64) 32 := by
  have stack := site.stack
  have count : coins.length = tx.body.inputs.val.length := by
    have found := site.found
    rw [Tx.inputCoins?, ite_eq_right site.plain, Tx.spentCoins?_eq_some_iff] at found
    exact found.length_eq.symm
  have lt' : j < tx.body.inputs.val.length := count ▸ lt
  have many := site.fit.many
  unfold largeLimit at many
  have rows : Rows p (InputAt p) 104 begin_ tx.body.inputs.val mm := by
    obtain ⟨-, s, first, -, -, rows⟩ := (site.object.frozen now.same).inputs
    have header := site.object.inputs.header.first now.same 8 (by decide)
    rwa [show s = begin_ by rw [← first, header, start]] at rows
  have row := rows.at lt'
  have fixed := row.record.fixed
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id now.regs
  have u8 := now.u8
  have u20 := now.u20
  have u24 := now.u24
  have u25 := now.u25
  have u26 := now.u26
  have keep := now.saved.host.keep
  have stackAll : H.Owned m (scriptStack r).1 (scriptStack r).2 := site.taken _ List.mem_cons_self
  have stackNow : H.Owned mm (scriptStack r).1 (scriptStack r).2 :=
    now.since.owned stackAll (site.off _ List.mem_cons_self)
  have viewStack : ∀ f ∈ F', Apart f (scriptStack r) :=
    now.spread.apart stackAll (site.off _ List.mem_cons_self)
  have room : ∃ k, V.room (r 12) mm (k + (V.cost + 1)) := by
    obtain ⟨k, all⟩ := site.room
    have most : (j + 1) * (V.cost + 1) ≤ coins.length * (V.cost + 1) := Nat.mul_le_mul_right _ lt
    rw [Nat.succ_mul] at most
    refine ⟨k, now.since.room _ (rooms_fewer (fun _ k => V.room_less k)
      (n := K.need tx coins - (units (40 * coins.length) + j * (V.cost + 1) + (V.cost + 1)))
      (by
        rw [show k + (V.cost + 1) + (units (40 * coins.length) + j * (V.cost + 1)) +
          (K.need tx coins - (units (40 * coins.length) + j * (V.cost + 1) + (V.cost + 1))) =
            k + K.need tx coins by omega]
        exact all))⟩
  have code := now.saved.code .checkInputScripts
  have part (a : Word) (n : Nat) (h : Part (a, n) (scriptStack r)) : H.Owned mm a n :=
    taken_part stackNow h
  have deep : Part (r 2 - 752#64 - 65536#64, 65536) (scriptStack r) := by region
  have callee : Owned p.readable p.writable 16 (r 2 - 752#64 - 65536#64, 65536) := by region
  rv_run code
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64CheckInputScriptsBase + 1816#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 752#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 12 := by subst regs'; rv_fact
  have w11 : w 11 = begin_ + BitVec.ofNat 64 (104 * j) := by subst regs'; rv_fact
  have wkept : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26, 27] w u := by
    subst regs'
    rv_keeps
  clear regs'
  refine leads_access (o := tx.body.inputs.val[j].prevout) access now.same
    ⟨by rw [w1]; decide, by rw [w2]; exact callee, by rw [w2]; exact part _ _ deep,
      fun f mem => by rw [w2]; exact (viewStack f mem).mono_right deep,
      by rw [w10]; exact now.view, by rw [w11]; exact row.point,
      .inl (by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit)),
      by rw [w10]; obtain ⟨k, room⟩ := room; exact ⟨k, rooms_fewer (fun _ k => V.room_less k)
        (n := 1) (by rwa [← Nat.add_assoc] at room)⟩⟩ keep ?_
  intro q heap F'' q2 kept' still step grown view shown
  rw [w1]
  rw [w2, w10] at step
  rw [w10] at view
  obtain ⟨coin, known, found⟩ := found_coin site.found site.plain lt'
  have coinIs : coin = coins[j] := by
    rw [List.getElem?_eq_getElem lt] at known
    exact (Option.some.inj known).symm
  rw [found, coinIs] at shown
  have a_ : ∃ a, q 10 = a := ⟨_, rfl⟩
  obtain ⟨a, q10⟩ := a_
  rw [q10] at shown
  obtain ⟨⟨fa, faMem, faPart⟩, s, coinAt, fs, fsMem, fsPart⟩ := shown
  have sav := fun _ : Unit => now.saved
  have viewCopy {x : Word} {n : Nat} (own : H.Owned mm x n) (off : ∀ f ∈ F', Apart f (x, n))
      (gap : Apart (r 2 - 752#64 - 65536#64, 65536) (x, n)) : Copy mm heap x x n :=
    step.copy own (List.forall_mem_append.mpr ⟨off, List.forall_mem_singleton.mpr gap⟩)
  have slot (x : Word) (n : Nat) (h : Part (x, n) (r 2 - 752#64, 752))
      : Copy mm heap x x n := by
    have inside : Part (x, n) (scriptStack r) := h.trans (by region)
    exact viewCopy (part _ _ inside) (fun f mem => (viewStack f mem).mono_right inside)
      ((show Apart (r 2 - 752#64 - 65536#64, 65536) (r 2 - 752#64, 752) by region).mono_right h)
  have header : Copy mm heap (r 2 - 632#64) (r 2 - 632#64) 24 := slot _ _ (by region)
  have lastAt := now.last
  have capacityAt := now.capacity
  have short : 40 * coins.length < 2 ^ 64 := by
    rw [count]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 40 ≤ 48)) many)
      (by decide)
  have room_ : b + BitVec.ofNat 64 (40 * j) ≠ b + BitVec.ofNat 64 (40 * coins.length) :=
    record_before lt short
  have value := coinAt.value
  have unspent := coinAt.unspent
  have object := coinAt.object
  obtain ⟨sp2, sp8, sp9, sp19, sp22, sp23, sp24, sp25, sp26, sp27⟩ :
      q 2 = r 2 - 752#64 ∧ q 8 = begin_ + BitVec.ofNat 64 (104 * j) ∧ q 9 = r 12 ∧
        q 19 = r 10 ∧ q 22 = r 16 ∧ q 23 = u 23 ∧ q 24 = 28#64 ∧
          q 25 = begin_ + BitVec.ofNat 64 (104 * coins.length) ∧
            q 26 = 18446744073709551615#64 ∧ q 27 = u 27 := by
    have same (k : Nat) (mem : k ∈ CoreSha.saved) (mine : k ∈ [2, 3, 4, 8, 9, 18, 19, 20, 22,
        23, 24, 25, 26, 27]) : q k = u k := (kept' k mem).trans (wkept k mine)
    refine ⟨q2.trans w2, (same 8 (by decide) (by decide)).trans u8,
      (same 9 (by decide) (by decide)).trans u9, (same 19 (by decide) (by decide)).trans u19,
      (same 22 (by decide) (by decide)).trans u22, same 23 (by decide) (by decide),
      (same 24 (by decide) (by decide)).trans u24, (same 25 (by decide) (by decide)).trans u25,
      (same 26 (by decide) (by decide)).trans u26, same 27 (by decide) (by decide)⟩
  have q18 : q 18 = 0#64 := ((kept' 18 (by decide)).trans (wkept 18 (by decide))).trans u18
  have q20 : q 20 = r 2 - 632#64 := ((kept' 20 (by decide)).trans (wkept 20 (by decide))).trans u20
  have keptRest : Keeps [3, 4] q r := fun k mem => by
    have low : k ∈ CoreSha.saved ∧ k ∈ [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26, 27] := by
      revert k mem
      decide
    exact ((kept' k low.1).trans (wkept k low.2)).trans (kept k mem)
  have code'' := (now.saved.code .checkInputScripts).frozen still
  rv_run code''
  rw [ite_eq_right unspent]
  rv_run code''
  rw [ite_eq_right room_]
  refine name_regs fun w' regs' => ?_
  have w'10 : w' 10 = a := by subst regs'; rv_fact
  have w'15 : w' 15 = coins[j].output.value.toBitVec := by subst regs'; rv_fact
  have w'21 : w' 21 = a := by subst regs'; rv_fact
  have w'27 : w' 27 = b + BitVec.ofNat 64 (40 * j) := by subst regs'; rv_fact
  have w'kept : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26] w' q := by
    subst regs'
    rv_keeps
  clear regs'
  have len := few coins[j] (List.getElem_mem lt)
  have tPart : Part (b + BitVec.ofNat 64 (40 * j), 40) (b, 40 * coins.length) :=
    part_slice (by omega)
  have blockHeap : H.Owned heap b (40 * coins.length) := step.owned now.taken now.off
  have stackHeap : H.Owned heap (scriptStack r).1 (scriptStack r).2 :=
    step.owned stackNow viewStack
  have blockStack : Apart (b, 40 * coins.length) (scriptStack r) := now.early.apart stackAll
  have viewBlock : ∀ f ∈ F'', Apart f (b, 40 * coins.length) := grown.apart now.taken now.off
  have allSpread : Spread H m F F'' := now.spread.trans now.since grown
  have viewStack' : ∀ f ∈ F'', Apart f (scriptStack r) :=
    allSpread.apart stackAll (site.off _ List.mem_cons_self)
  have temps : Part (r 2 - 4848#64, 4112) (scriptStack r) := by region
  have coinPart : Apart (a, 48) (b, 40 * coins.length) := (viewBlock fa faMem).mono faPart
  have textPart : Apart (s, coins[j].output.scriptPubKey.code.val.length)
      (b, 40 * coins.length) := (viewBlock fs fsMem).mono fsPart
  have top : w' 2 = r 2 - 752#64 := (w'kept 2 (by decide)).trans sp2
  have low : w' 2 - 4096#64 = r 2 - 4848#64 := by
    rw [top, BitVec.sub_sub]
    rfl
  have record : SpentSite p H w' a (b + BitVec.ofNat 64 (40 * j)) s coins[j] heap := by
    refine ⟨coinAt, len, BtcLean.Impl.ISA.RV64.Parse.owned_row now.own lt rfl,
      taken_part blockHeap tPart,
      by rw [low]; region, by rw [low]; exact taken_part stackHeap temps,
      ⟨(coinPart.mono_right tPart).symm, (textPart.mono_right tPart).symm⟩, ?_, ?_, w'10,
      by rw [w'15, value], w'21, (w'kept 24 (by decide)).trans sp24, w'27⟩
    · rw [low]
      exact ⟨(((viewStack' fa faMem).mono faPart).mono_right temps).symm,
        (((viewStack' fs fsMem).mono fsPart).mono_right temps).symm,
        ((blockStack.mono tPart).mono_right temps).symm⟩
    · obtain ⟨k, room⟩ := room
      refine ⟨k, V.room_heap (step.room (k + 1) ?_)⟩
      rw [show k + 1 + V.cost = k + (V.cost + 1) by omega]
      exact room
  have codeHeap := now.saved.code.frozen still
  refine (Leads.frozen keep (leads_spentScript codeHeap heaps keep record)).bind
    fun out ⟨⟨at_, done⟩, frozen⟩ => ?_
  obtain ⟨pc, q', out⟩ := out
  dsimp only at at_ done frozen
  subst at_
  obtain ⟨kept'', valueOut, sinceOut, d, script, newBlocks⟩ := done
  rw [low] at sinceOut
  have lastOut : readLE out (r 2 - 624#64) 8 = b + BitVec.ofNat 64 (40 * j) := by
    have copy : Copy heap out (r 2 - 624#64) (r 2 - 624#64) 8 := by
      refine sinceOut.copy (taken_part stackHeap
        (show Part (r 2 - 624#64, 8) (scriptStack r) by region))
        (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩)
      · exact apart_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl
      · exact (blockStack.mono tPart).mono_right (by region)
    have := header
    have := lastAt
    rv_fact
  have s8' : q' 8 = begin_ + BitVec.ofNat 64 (104 * j) :=
    ((kept'' 8 (by decide)).trans (w'kept 8 (by decide))).trans sp8
  have s2' : q' 2 = r 2 - 752#64 := (kept'' 2 (by decide)).trans top
  have s25' : q' 25 = begin_ + BitVec.ofNat 64 (104 * coins.length) :=
    ((kept'' 25 (by decide)).trans (w'kept 25 (by decide))).trans sp25
  have stillOut : Frozen p mm out := still.trans frozen
  have codeOut := (now.saved.code .checkInputScripts).frozen stillOut
  have fromOut : ∀ next, Frozen p out next → Frozen p heap next ∧ Frozen p mm next :=
    fun _ h => ⟨frozen.trans h, stillOut.trans h⟩
  rv_run codeOut
  rw [show r 2 + 18446744073709550992#64 = r 2 - 624#64 by
    rw [BitVec.sub_eq_add_neg]; rfl]
  have next40 : b + (BitVec.ofNat 64 (40 * j) + 40#64) = b + BitVec.ofNat 64 (40 * (j + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have next104 : begin_ + (BitVec.ofNat 64 (104 * j) + 104#64) =
      begin_ + BitVec.ofNat 64 (104 * (j + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have atEnd : begin_ + BitVec.ofNat 64 (104 * coins.length) =
      begin_ + (BitVec.ofNat 64 (104 * j) + 104#64) ↔ j + 1 = coins.length := by
    rw [next104]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have small : 104 * coins.length < 2 ^ 64 := by
      rw [count]
      exact Nat.lt_of_le_of_lt (by clear * - many; omega : 104 * tx.body.inputs.val.length ≤
        3 * 268435456) (by decide)
    have := congrArg BitVec.toNat ((BitVec.add_right_inj begin_).mp eq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ lt) small)] at this
    exact Nat.eq_of_mul_eq_mul_left (by decide) this.symm
  rw [next40]
  refine leads_pause (known := fun last => Changes [(r 2 - 624#64, 8)] out last ∧
    readLE last (r 2 - 624#64) 8 = b + BitVec.ofNat 64 (40 * (j + 1)))
    ⟨by region, by rv_fact⟩ ?_
  rintro last ⟨stored, lastNew⟩
  -- The changes of the round.
  have t624 : Part (r 2 - 624#64, 8) (scriptStack r) := by region
  have stackOut : H.Owned out (scriptStack r).1 (scriptStack r).2 :=
    fun i lt => sinceOut.owned stackHeap i lt
  have write624 : ∀ g ∈ [(r 2 - 624#64, 8)], Span p.writable g.1 g.2 :=
    List.forall_mem_singleton.mpr
      (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write)
  have stores : Since H [] [(r 2 - 624#64, 8)] 0 out last :=
    Since.changes stored (List.forall_mem_singleton.mpr (taken_part stackOut t624))
  have later : Since H []
      [(r 2 - 4848#64, 4112), (b + BitVec.ofNat 64 (40 * j), 40), (r 2 - 624#64, 8)] 1 heap last :=
    (sinceOut.parts fun g mem => ⟨g, by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · exact .tail _ (List.mem_singleton.mp mem ▸ .head _), .refl⟩).trans
      (stores.parts fun g mem => ⟨g, List.mem_singleton.mp mem ▸ .tail _ (.tail _ (.head _)),
        .refl⟩) (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have frozenLast : Frozen p heap last := (fromOut _ (changes_frozen (p := p) stored write624)).1
  have clearStack {x : Word × Nat} (inside : Part x (scriptStack r)) : ∀ f ∈ F'', Apart x f :=
    fun f mem => ((viewStack' f mem).mono_right inside).symm
  have viewLast : V.holds (r 12) utxos F'' last ∧
      ∀ k, V.room (r 12) heap (k + 1) → V.room (r 12) last k := by
    have apart : ∀ q ∈ ([] : List (Word × Nat)) ++
        [(r 2 - 4848#64, 4112), (b + BitVec.ofNat 64 (40 * j), 40), (r 2 - 624#64, 8)],
        ∀ f ∈ F'', Apart q f := by
      simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨clearStack temps, fun f mem => ((viewBlock f mem).mono_right tPart).symm,
        clearStack t624⟩
    exact ⟨V.after view later frozenLast (by simp) apart,
      V.room_after view later frozenLast (by simp) apart⟩
  have round : Through H (V.room (r 12)) F'
      [(r 2 - 752#64 - 65536#64, 65536), (r 2 - 4848#64, 4112),
        (b + BitVec.ofNat 64 (40 * j), 40), (r 2 - 624#64, 8)] (V.cost + 1) mm last :=
    (step.parts fun g mem => ⟨g, List.mem_singleton.mp mem ▸ .head _, .refl⟩).join
      (later.beside viewLast.2) grown fun g mem =>
        .inl ⟨g, List.mem_append_right _ (.tail _ mem), .refl⟩
  have carry {x : Word} {n : Nat} (own : H.Owned mm x n) (off : ∀ f ∈ F', Apart f (x, n))
      (gap : ∀ q ∈ [(r 2 - 752#64 - 65536#64, 65536), (r 2 - 4848#64, 4112),
        (b + BitVec.ofNat 64 (40 * j), 40), (r 2 - 624#64, 8)], Apart q (x, n)) :
      Copy mm last x x n := round.copy own (List.forall_mem_append.mpr ⟨off, gap⟩)
  -- The slots of the frame.
  have slotKept (x : Word) (n : Nat) (upper : Part (x, n) (r 2 - 736#64, 736))
      (other : Apart (r 2 - 624#64, 8) (x, n)) : Copy mm last x x n := by
    have inside : Part (x, n) (scriptStack r) := upper.trans (by region)
    refine carry (part _ _ inside) (fun f mem => (viewStack f mem).mono_right inside) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(show Apart (r 2 - 752#64 - 65536#64, 65536) (r 2 - 736#64, 736) by region).mono_right
        upper,
      (show Apart (r 2 - 4848#64, 4112) (r 2 - 736#64, 736) by region).mono_right upper,
      (blockStack.mono tPart).mono_right inside, other⟩
  have frozenAll : Frozen p mm last := (fromOut _ (changes_frozen (p := p) stored write624)).2
  have savedLast : ScriptSaved p lib cell r flags last :=
    now.saved.copied frozenAll
      (slotKept (r 2 - 736#64) 8 (by region) (by region))
      (slotKept (r 2 - 720#64) 8 (by region) (by region))
      (slotKept (r 2 - 704#64) 8 (by region) (by region))
      (slotKept (r 2 - 644#64) 4 (by region) (by region))
      (slotKept (r 2 - 120#64) 120 (by region) (by region))
  have firstLast : readLE last (r 2 - 632#64) 8 = b :=
    (read_copied (slotKept (r 2 - 632#64) 8 (by region) (by region))).trans now.first
  have capacityLast : readLE last (r 2 - 616#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) :=
    (read_copied (slotKept (r 2 - 616#64) 8 (by region) (by region))).trans now.capacity
  have checkLast : readLE last (r 2 - 728#64) 8 = r 2 - 384#64 :=
    (read_copied (slotKept (r 2 - 728#64) 8 (by region) (by region))).trans now.check
  -- The records before this one.
  have recordGap {o k : Nat} (before : o + k ≤ 40 * j) :
      Copy mm last (b + BitVec.ofNat 64 o) (b + BitVec.ofNat 64 o) k ∧
        ∀ f ∈ F', Apart f (b + BitVec.ofNat 64 o, k) := by
    have slice : Part (b + BitVec.ofNat 64 o, k) (b, 40 * coins.length) := part_slice (by omega)
    have off : ∀ f ∈ F', Apart f (b + BitVec.ofNat 64 o, k) := fun f mem =>
      (now.off f mem).mono_right slice
    refine ⟨carry (taken_part now.taken slice) off ?_, off⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((blockStack.mono slice).mono_right deep).symm,
      ((blockStack.mono slice).mono_right temps).symm,
      slice_apart before (by omega), ((blockStack.mono slice).mono_right t624).symm⟩
  -- The blocks of the scripts.
  have oldBlocks : ∀ q ∈ scriptBlocks outs, ∀ g ∈ F' ++
      [(r 2 - 752#64 - 65536#64, 65536), (r 2 - 4848#64, 4112),
        (b + BitVec.ofNat 64 (40 * j), 40), (r 2 - 624#64, 8)], Apart g q := by
    intro q mem
    obtain ⟨-, gained, -, off⟩ := now.blocks q mem
    have fromStack : Apart q (scriptStack r) :=
      gained.apart stackAll (site.off _ List.mem_cons_self)
    refine List.forall_mem_append.mpr ⟨off, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(fromStack.mono_right deep).symm, (fromStack.mono_right temps).symm,
      ((List.pairwise_cons.mp now.gaps).1 q mem).mono tPart, (fromStack.mono_right t624).symm⟩
  have newTaken : ∀ g ∈ scriptBlock d coins[j].output.scriptPubKey.code.val.length,
      (∀ f ∈ F'', Apart f g) ∧ Apart g (b, 40 * coins.length) ∧
        (∀ q ∈ scriptBlocks outs, Apart q g) ∧ Gained H m F g ∧ H.Owned last g.1 g.2 := by
    intro g mem
    obtain ⟨-, unused, own⟩ := newBlocks g mem
    refine ⟨fun f inside => (unused.apart (V.taken view f inside)).symm,
      unused.apart blockHeap, fun q old => ?_, fun x hit outside taken => ?_,
      stores.owned own⟩
    · obtain ⟨-, -, held, off⟩ := now.blocks q old
      exact (unused.apart (step.owned held off)).symm
    · exact unused x hit (step.used x (now.since.used x taken outside)
        (now.spread x taken outside))
  have split : scriptBlocks (outs ++ [(coins[j].output.scriptPubKey.code.val, d)]) =
      scriptBlocks outs ++ scriptBlock d coins[j].output.scriptPubKey.code.val.length := by
    simp [scriptBlocks]
  have newScript : TempScript p H (b + BitVec.ofNat 64 (40 * j + 8))
      coins[j].output.scriptPubKey.code.val d last := by
    have at8 : b + BitVec.ofNat 64 (40 * j) + 8#64 = b + BitVec.ofNat 64 (40 * j + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [at8] at script
    have slice : Part (b + BitVec.ofNat 64 (40 * j + 8), 32) (b, 40 * coins.length) :=
      part_slice (by omega)
    refine script.through (taken_part (sinceOut.owned blockHeap) slice) (F := [])
      (stores.plain) ?_ ?_ fun g mem => (newBlocks g mem).1
    · simp only [List.nil_append, List.forall_mem_singleton]
      exact ((blockStack.mono slice).mono_right t624).symm
    · intro g mem
      simp only [List.nil_append, List.forall_mem_singleton]
      exact ((newBlocks g mem).2.1.apart (taken_part stackHeap t624)).symm
  refine .done ⟨(coins[j].output.scriptPubKey.code.val, d), F'', ?_, ?_,
    slotKept (r 2 - 608#64) 32 (by region) (by region)⟩
  swap
  · change (if _ then _ else _) = _
    by_cases h : j + 1 = coins.length
    · rw [ite_eq_left (atEnd.mpr h), ite_eq_left h]
      rfl
    · rw [ite_eq_right fun eq => h (atEnd.mp eq), ite_eq_right h]
      rfl
  have regs' : Keeps [2, 3, 4, 9, 18, 19, 20, 22, 23, 24, 25, 26]
      (Btcd.RiscV.put (Btcd.RiscV.put q' 15 (b + BitVec.ofNat 64 (40 * (j + 1)))) 8
        (begin_ + (BitVec.ofNat 64 (104 * j) + 104#64))) q := by
    intro k mem
    have both : k ∈ spentSaved ∧ k ∈ [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26] ∧
        k ≠ 15 ∧ k ≠ 8 := by
      revert k mem
      decide
    have outer : Keeps [2, 3, 4, 9, 18, 19, 20, 22, 23, 24, 25, 26]
        (Btcd.RiscV.put (Btcd.RiscV.put q' 15 (b + BitVec.ofNat 64 (40 * (j + 1)))) 8
          (begin_ + (BitVec.ofNat 64 (104 * j) + 104#64))) q' := by rv_keeps
    exact (outer k mem).trans ((kept'' k both.1).trans (w'kept k both.2.1))
  constructor
  case regs =>
    exact ⟨(regs' 2 (by decide)).trans sp2, (regs' 9 (by decide)).trans sp9,
      (regs' 18 (by decide)).trans q18, (regs' 19 (by decide)).trans sp19,
      (regs' 22 (by decide)).trans sp22, (regs' 23 (by decide)).trans (sp23.trans u23),
      fun k mem => by
        have inside : k ∈ [2, 3, 4, 9, 18, 19, 20, 22, 23, 24, 25, 26] ∧ k ∈ [3, 4] := by
          revert k mem
          decide
        exact (regs' k inside.1).trans (keptRest k inside.2)⟩
  case u8 => exact next104
  case u20 => exact (regs' 20 (by decide)).trans q20
  case u24 => exact (regs' 24 (by decide)).trans sp24
  case u25 => exact (regs' 25 (by decide)).trans sp25
  case u26 => exact (regs' 26 (by decide)).trans sp26
  case saved => exact savedLast
  case same => exact now.same.trans frozenAll
  case first => exact firstLast
  case last => exact lastNew
  case capacity => exact capacityLast
  case check => exact checkLast
  case live =>
    exact round.blocks b _ (by omega) now.nonzero now.live
      (outside_apart now.off (by rw [Hits, BitVec.sub_self]; show 0 < 40 * coins.length; omega))
  case nonzero => exact now.nonzero
  case own => exact now.own
  case early => exact now.early
  case taken => exact round.owned now.taken now.off
  case off => exact viewBlock
  case count => rw [List.length_append, now.count]; rfl
  case scripts =>
    rw [List.take_succ_eq_append_getElem lt, List.map_append, List.map_append, now.scripts]
    rfl
  case amounts =>
    intro i inside before
    rcases Nat.lt_succ_iff_lt_or_eq.mp before with old | rfl
    · exact (read_copied (recordGap (o := 40 * i) (k := 8) (by omega)).1).trans
        (now.amounts i inside old)
    · have apart : Apart (r 2 - 624#64, 8) (b + BitVec.ofNat 64 (40 * i), 8) :=
        ((blockStack.mono (part_slice (o := 40 * i) (k := 8) (by omega))).mono_right t624).symm
      exact (read_copied (changes_copy stored (List.forall_mem_singleton.mpr apart))).trans
        (valueOut.trans value)
  case rows =>
    intro i inside
    have size : i < outs.length + 1 := by simpa using inside
    rcases Nat.lt_succ_iff_lt_or_eq.mp size with old | new
    · have before : i < j := now.count ▸ old
      rw [List.getElem_append_left old]
      have slice := recordGap (o := 40 * i + 8) (k := 32) (by omega)
      have part32 : Part (b + BitVec.ofNat 64 (40 * i + 8), 32) (b, 40 * coins.length) :=
        part_slice (by omega)
      have blocksOf : ∀ g ∈ scriptBlock outs[i].2 outs[i].1.length, g ∈ scriptBlocks outs :=
        fun g mem => List.mem_flatMap.mpr ⟨_, List.getElem_mem old, mem⟩
      refine (now.rows i old).through (taken_part now.taken part32) round ?_
        (fun g mem => oldBlocks g (blocksOf g mem))
        fun g mem => (now.blocks g (blocksOf g mem)).1
      refine List.forall_mem_append.mpr ⟨slice.2, ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨((blockStack.mono part32).mono_right deep).symm,
        ((blockStack.mono part32).mono_right temps).symm,
        slice_apart (by omega) (by omega), ((blockStack.mono part32).mono_right t624).symm⟩
    · have here : (outs ++ [(coins[j].output.scriptPubKey.code.val, d)])[i] =
          (coins[j].output.scriptPubKey.code.val, d) := by
        simp [new]
      rw [here, new, now.count]
      exact newScript
  case blocks =>
    rw [split]
    refine List.forall_mem_append.mpr ⟨fun q mem => ?_, fun q mem => ?_⟩
    · obtain ⟨nonzero, gained, held, off⟩ := now.blocks q mem
      exact ⟨nonzero, gained, round.owned held off, grown.apart held off⟩
    · obtain ⟨view', -, -, gained, held⟩ := newTaken q mem
      exact ⟨(newBlocks q mem).1, gained, held, view'⟩
  case gaps =>
    rw [split, ← List.cons_append]
    refine List.pairwise_append.mpr ⟨now.gaps, ?_, fun x old g mem => ?_⟩
    · unfold scriptBlock
      split <;> simp
    · rcases List.mem_cons.mp old with rfl | old
      · exact (newTaken g mem).2.1.symm
      · exact (newTaken g mem).2.2.1 x old
  case view => exact viewLast.1
  case spread => exact allSpread
  case since =>
    have cost : units (40 * coins.length) + (j + 1) * (V.cost + 1) =
        units (40 * coins.length) + j * (V.cost + 1) + (V.cost + 1) := by
      rw [Nat.add_mul j 1, Nat.one_mul, ← Nat.add_assoc]
    rw [cost]
    refine now.since.join round now.spread ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨_, List.mem_append_right _ (.head _), deep⟩,
      .inl ⟨_, List.mem_append_right _ (.head _), temps⟩,
      .inr fun x hit => now.early x (tPart x hit),
      .inl ⟨_, List.mem_append_right _ (.head _), t624⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
