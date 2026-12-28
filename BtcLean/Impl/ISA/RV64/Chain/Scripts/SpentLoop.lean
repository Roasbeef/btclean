import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentPrepare
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentReserve
import BtcLean.Impl.ISA.RV64.Chain.Scripts.SpentRound

/-!
# The loop that fills the spent outputs, from entry to exit

The loop starts with the empty vector and runs one round for each input. It ends with the output
that each input spends.

Checked claims:

* `leads_spentStart`: the loop starts with an empty vector.
* `leads_spentRounds`: the loop fills the vector.
* `leads_spentLoop`: the function has the list of the spent outputs.
* `SpentFill.list`: the full vector is the list of the spent outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b begin_ : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F F' : List (Word × Nat)} {m mid mm : Memory} {j : Nat}
  {outs : List (List UInt8 × Word)} {s : State}

/-- The end of the inputs is not their start. -/
private theorem inputs_end (a : Word) {n : Nat} (some : 0 < n) (many : 104 * n < 2 ^ 64) :
    a + BitVec.ofNat 64 (104 * n) ≠ a := fun h => by
  have zero : BitVec.ofNat 64 (104 * n) = 0#64 := by
    have := congrArg (fun x => x - a) h
    simpa only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.sub_self] using this
  have := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt many] at this
  exact Nat.ne_of_gt (by omega : 0 < 104 * n) this

set_option maxRecDepth 65536 in
/-- The loop starts with an empty vector. -/
theorem leads_spentStart (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (count : coins.length = tx.body.inputs.val.length)
    (changes : Changes [(r 2 - 4848#64, 4848)] m mid)
    (now : AtReserved p lib H cell r flags coins.length mid b begin_ s) :
    Leads p lib s fun out =>
      readLE m (r 10) 8 = begin_ ∧ out.pc = coreRV64CheckInputScriptsBase + 1802#64 ∧
        Copy mid out.mem (r 2 - 608#64) (r 2 - 608#64) 32 ∧
        SpentFill p lib H V cell r flags utxos coins F m b begin_ 0 [] F out.regs out.mem := by
  obtain ⟨pc, u, mm⟩ := s
  obtain ⟨at_, regs, u8, u25, head, saved, low, high, limit, check, framed, key, zeroed, grown,
    stores, grant, written⟩ := now
  dsimp only at at_ regs u8 u25 head saved low high limit check framed written
  subst at_
  have stack := site.stack
  have some := site.fit.some
  have many := site.fit.many
  unfold largeLimit at many
  rw [← count] at some many
  have stackAll : H.Owned m (scriptStack r).1 (scriptStack r).2 := site.taken _ List.mem_cons_self
  have below : H.Owned m (r 2 - 4848#64) 4848 :=
    taken_part stackAll (show Part (r 2 - 4848#64, 4848) (scriptStack r) by region)
  have same : Frozen p m mid := changes_frozen (p := p) changes
    (List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))
  have start : readLE m (r 10) 8 = begin_ := by
    have header := site.object.inputs.header.first (same.trans framed) 8 (by decide)
    exact header.symm.trans head
  have one : Since H [] [(r 2 - 4848#64, 4848)] 0 m mid :=
    Since.changes changes (List.forall_mem_singleton.mpr below)
  have slots {heap : Memory} {k : Nat} (h : Since H [] [(r 2 - 4848#64, 4848)] k m heap) :
      ∀ q ∈ [(r 2 - 632#64, 24)], H.Owned heap q.1 q.2 :=
    List.forall_mem_singleton.mpr (h.owned
      (taken_part below (show Part (r 2 - 632#64, 24) (r 2 - 4848#64, 4848) by region)))
  have inside : ∀ q ∈ [(r 2 - 632#64, 24)], ∃ t ∈ [(r 2 - 4848#64, 4848)], Part q t :=
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  have two := (Since.changes stores (slots one)).parts inside
  have upToZeroed : Since H [] [(r 2 - 4848#64, 4848)] 0 m zeroed :=
    one.trans two (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have three : Since H [] [(r 2 - 4848#64, 4848)] (units (40 * coins.length)) zeroed grown :=
    (Since.grant grant).parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have upToGrown : Since H [] [(r 2 - 4848#64, 4848)] (0 + units (40 * coins.length)) m grown :=
    upToZeroed.trans three (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have four := (Since.changes written (slots upToGrown)).parts inside
  have since : Since H [] [(r 2 - 4848#64, 4848)] (units (40 * coins.length)) m mm := by
    have all := upToGrown.trans four (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
    rwa [Nat.add_zero, Nat.zero_add] at all
  have frozen : Frozen p m mm := same.trans framed
  have apart : ∀ q ∈ ([] : List (Word × Nat)) ++ [(r 2 - 4848#64, 4848)], ∀ f ∈ F, Apart q f := by
    rw [List.nil_append]
    refine List.forall_mem_singleton.mpr fun f mem => ?_
    exact ((site.off _ List.mem_cons_self f mem).mono_right
      (show Part (r 2 - 4848#64, 4848) (scriptStack r) by region)).symm
  have early : Unused H m (b, 40 * coins.length) := (unused_grant grant).since upToZeroed
  have vector : H.Owned grown b (40 * coins.length) := H.inside _ _ _ grant.live
  have code := saved.code .checkInputScripts
  have keep := saved.host.keep
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  have more := inputs_end begin_ some (by omega)
  rv_run code 1802
  rw [ite_eq_right more]
  refine .done ⟨start, rfl, key, ?_⟩
  exact
    { regs := regs.after (by dsimp only; rv_keeps)
      u8 := by dsimp only; rv_fact
      u20 := by
        dsimp only
        rw [show r 2 - 632#64 = r 2 - 752#64 + 120#64 by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        rv_fact
      u24 := by dsimp only; rv_fact
      u25 := by dsimp only; rv_fact
      u26 := by dsimp only; rv_fact
      saved := saved
      same := frozen
      first := low
      last := by simpa using high
      capacity := limit
      check := check
      live := (Since.changes written (slots upToGrown)).blocks _ _ (by omega) grant.nonzero
        grant.live (by simp)
      nonzero := grant.nonzero
      own := grant_owned grant
      early := early
      taken := (Since.changes written (slots upToGrown)).owned vector
      off := fun f mem => (early.apart (V.taken site.view f mem)).symm
      count := rfl
      scripts := rfl
      amounts := fun _ _ h => absurd h (Nat.not_lt_zero _)
      rows := fun _ h => absurd h (Nat.not_lt_zero _)
      blocks := fun _ h => absurd h List.not_mem_nil
      gaps := List.pairwise_singleton _ _
      view := V.after site.view since frozen (by simp) apart
      spread := Spread.refl
      since := by
        rw [Nat.zero_mul, Nat.add_zero]
        refine (since.through (F := F) (R := V.room (r 12)) (by simp) (by simp)
          (V.room_after site.view since frozen (by simp) apart)).parts ?_
        exact List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩ }

/-- The loop fills the vector. -/
theorem leads_spentRounds (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (access : AccessesCoins V lib m) (heaps : lib.Covers (heapLibrary H))
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (budget : units (40 * coins.length) + coins.length * (V.cost + 1) ≤ K.need tx coins)
    (start : readLE m (r 10) 8 = begin_) (lt : j < coins.length)
    (now : SpentFill p lib H V cell r flags utxos coins F m b begin_ j outs F' u mm) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1802#64, u, mm⟩ fun out =>
      out.pc = coreRV64CheckInputScriptsBase + 1972#64 ∧
        Copy mm out.mem (r 2 - 608#64) (r 2 - 608#64) 32 ∧ ∃ outs' F'',
          SpentFill p lib H V cell r flags utxos coins F m b begin_ coins.length outs' F''
            out.regs out.mem := by
  induction left : coins.length - j generalizing j outs F' u mm with
  | zero => omega
  | succ k ih =>
    refine (leads_spentRound site access heaps few budget start lt now).bind fun out back => ?_
    obtain ⟨pc, w, heap⟩ := out
    obtain ⟨o, F'', next, at_, key⟩ := back
    dsimp only at next at_ key
    by_cases done : j + 1 = coins.length
    · rw [ite_eq_left done] at at_
      rw [done] at next
      exact .done ⟨at_, key, _, _, next⟩
    · rw [ite_eq_right done] at at_
      subst at_
      refine (ih (by omega) next (by omega)).mono fun last ⟨end_, later, all⟩ => ?_
      exact ⟨end_, fun o lt => (later o lt).trans (key o lt), all⟩

/-- The function collects the outputs that the inputs spend. -/
theorem leads_spentLoop (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (access : AccessesCoins V lib m) (heaps : lib.Covers (heapLibrary H))
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (budget : units (40 * coins.length) + coins.length * (V.cost + 1) ≤ K.need tx coins)
    (count : coins.length = tx.body.inputs.val.length)
    (changes : Changes [(r 2 - 4848#64, 4848)] m mid)
    (now : AtReserved p lib H cell r flags coins.length mid b begin_ s) :
    Leads p lib s fun out =>
      out.pc = coreRV64CheckInputScriptsBase + 1972#64 ∧
        Copy mid out.mem (r 2 - 608#64) (r 2 - 608#64) 32 ∧ ∃ outs F',
          SpentFill p lib H V cell r flags utxos coins F m b begin_ coins.length outs F'
            out.regs out.mem := by
  refine (leads_spentStart site count changes now).bind fun out ⟨start, at_, key, first⟩ => ?_
  obtain ⟨pc, w, heap⟩ := out
  dsimp only at at_ key first
  subst at_
  have some := site.fit.some
  rw [← count] at some
  refine (leads_spentRounds site access heaps few budget start some first).mono
    fun last ⟨end_, later, all⟩ => ?_
  exact ⟨end_, fun o lt => (later o lt).trans (key o lt), all⟩

/-- The full vector is the list of the spent outputs. -/
theorem SpentFill.list (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (count : coins.length = tx.body.inputs.val.length)
    (h : SpentFill p lib H V cell r flags utxos coins F m b begin_ coins.length outs F' u mm) :
    SpentList p H r coins b outs mm := by
  have some := site.fit.some
  have many := site.fit.many
  rw [← count] at some many
  have length := h.count
  have data : (r 16, 296) ∈ scriptRanges K r := .tail _ (.tail _ (.head _))
  have apart {q : Word × Nat} (mem : q ∈ scriptRanges K r) :
      ∀ g ∈ outputRanges b outs, Apart q g := by
    intro g inOutputs
    rw [outputRanges, length] at inOutputs
    rcases List.mem_cons.mp inOutputs with rfl | inBlocks
    · exact (h.early.apart (site.taken q mem)).symm
    · exact ((h.blocks g inBlocks).2.1.apart (site.taken q mem) (site.off q mem)).symm
  refine
    { first := h.first
      last := h.last
      capacity := h.capacity
      check := h.check
      spent :=
        { some := length ▸ some
          live := length ▸ h.live
          nonzero := h.nonzero
          own := length ▸ h.own
          small := by
            rw [length]
            unfold largeLimit at many ⊢
            omega
          rows := h.rows
          valid := fun out inOuts q inBlock =>
            (h.blocks q (List.mem_flatMap.mpr ⟨out, inOuts, inBlock⟩)).1
          gaps := by
            rw [outputRanges, length]
            exact h.gaps }
      scripts := by rw [h.scripts, List.take_length]
      amounts := fun i lt => h.amounts i lt lt
      off := fun g mem => ⟨apart List.mem_cons_self g mem, apart data g mem⟩ }

end BtcLean.Impl.ISA.RV64.Chain
