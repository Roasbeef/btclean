import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey

/-!
# The list of spent outputs

The data object is fresh, so the function collects the outputs that the inputs spend. It reserves a
vector with one record of 40 bytes for each input.

Checked claims:

* `leads_spentReserve`: the function has an empty vector with room for all records.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b begin_ : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m mid : Memory}

/-- The vector for the spent outputs is empty and has room for one record per input. The first
input is at `begin_`. The slot of the script cache key is as before. -/
def AtReserved (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (flags : Flags) (n : Nat) (mid : Memory) (b begin_ : Word) (out : State) :
    Prop :=
  out.pc = coreRV64CheckInputScriptsBase + 1790#64 ∧ ScriptRegs r out.regs ∧
    out.regs 8 = begin_ ∧ out.regs 25 = begin_ + BitVec.ofNat 64 (104 * n) ∧
    readLE out.mem (r 10) 8 = begin_ ∧
    ScriptSaved p lib cell r flags out.mem ∧
    readLE out.mem (r 2 - 632#64) 8 = b ∧ readLE out.mem (r 2 - 624#64) 8 = b ∧
    readLE out.mem (r 2 - 616#64) 8 = b + BitVec.ofNat 64 (40 * n) ∧
    readLE out.mem (r 2 - 728#64) 8 = r 2 - 384#64 ∧
    Frozen p mid out.mem ∧ Copy mid out.mem (r 2 - 608#64) (r 2 - 608#64) 32 ∧
    ∃ zeroed grown, Changes [(r 2 - 632#64, 24)] mid zeroed ∧
      H.Grant [(r 2 - 752#64 - 4096#64, 4096)] zeroed grown (40 * n) b ∧
        Changes [(r 2 - 632#64, 24)] grown out.mem

/-- The signs of the size of the inputs. -/
private theorem spread (a : Word) {n : Nat} (some : 0 < n) (many : 48 * n ≤ 268435456) :
    a + BitVec.ofNat 64 (104 * n) - a = BitVec.ofNat 64 (104 * n) ∧
      ¬(BitVec.ofNat 64 (104 * n)).toInt < 0 ∧ BitVec.ofNat 64 (104 * n) ≠ 0#64 := by
  have small : (BitVec.ofNat 64 (104 * n)).toNat = 104 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [BitVec.add_comm, BitVec.add_sub_cancel], ?_, fun h => ?_⟩
  · rw [BitVec.toInt_eq_toNat_of_lt (by rw [small]; omega), small]
    omega
  · have := congrArg BitVec.toNat h
    rw [small] at this
    exact Nat.ne_of_gt (by omega : 0 < 104 * n) this

private theorem forty (n : Nat) :
    (BitVec.ofNat 64 n <<< 2 + BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (40 * n) := by
  rw [show 40 * n = n * 40 by omega, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

set_option maxRecDepth 65536 in
/-- The function reserves the vector of the spent outputs. -/
theorem leads_spentReserve (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (heapCalls : lib.Covers (heapLibrary H)) (regs : ScriptRegs r u)
    (changes : Changes [(r 2 - 4848#64, 4848)] m mid)
    (saved : ScriptSaved p lib cell r flags mid)
    (check : readLE mid (r 2 - 728#64) 8 = r 2 - 384#64)
    (room : ∃ k, H.room mid (k + units (40 * tx.body.inputs.val.length))) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 436#64, u, mid⟩ fun out =>
      ∃ b begin_, AtReserved p lib H cell r flags tx.body.inputs.val.length mid b begin_ out := by
  have stack := site.stack
  have saved1' : ∀ first, ScriptSaved p lib cell r flags first →
      ∀ next, Changes [(r 2 - 632#64, 24)] first next → ScriptSaved p lib cell r flags next :=
    fun first held next changed =>
      held.copied (changes_frozen (p := p) changed (List.forall_mem_singleton.mpr
          (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl site.stack.write)))
        (changes_copy changed (List.forall_mem_singleton.mpr (by region)))
        (changes_copy changed (List.forall_mem_singleton.mpr (by region)))
        (changes_copy changed (List.forall_mem_singleton.mpr (by region)))
        (changes_copy changed (List.forall_mem_singleton.mpr (by region)))
        (changes_copy changed (List.forall_mem_singleton.mpr (by region)))
  have saved1 : ∀ next, Frozen p mid next → Changes [(r 2 - 632#64, 24)] mid next →
      ScriptSaved p lib cell r flags next := fun next _ changed => saved1' mid saved next changed
  have code := saved.code .checkInputScripts
  have keep := saved.host.keep
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  have same : Frozen p m mid := changes_frozen (p := p) changes
    (List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))
  have object := site.object.frozen same
  obtain ⟨⟨constant, fixed, inverse⟩, -, -⟩ := (site.inverses.frozen same).words
  have data := site.data
  have fresh : readLE mid (r 16 + 288#64) 1 = 0#64 := by
    have apart := site.own.2.1
    have byte := changes.byte (a := r 16) (n := 296) (i := 288) (by region) (by decide)
    have zero : mid (r 16 + 288#64) = 0 := byte.trans (site.zeros 288 (by decide))
    simp [readLE, zero]
  obtain ⟨begin_, first, last, limit, rows⟩ := object.inputs.rows
  have header := object.inputs.header.shown
  rv_run code
  rv_run code
  have some := site.fit.some
  have many := site.fit.many
  unfold largeLimit at many
  obtain ⟨size, sign, nonzero⟩ := spread begin_ some many
  rw [size, ite_eq_right sign]
  rv_run code
  rw [ite_eq_right nonzero]
  rv_run code
  have count : (BitVec.ofNat 64 (104 * tx.body.inputs.val.length)).sshiftRight 3 *
      readLE m 9417776#64 8 = BitVec.ofNat 64 tx.body.inputs.val.length := by
    rw [site.inverses.words.1.2.2]
    exact count_rows (k := 13) (by decide) (by omega)
  have gap : Apart (scriptStack r) (9417776#64, 8) :=
    apart_fixed fixed stack.write (fun _ h => h) (fun _ h => h)
  have refl : Changes [(r 2 - 632#64, 24)] mid mid := fun _ _ => rfl
  refine leads_pause (known := fun next => Changes [(r 2 - 632#64, 24)] mid next ∧
    readLE next (r 2 - 632#64) 8 = 0#64 ∧ readLE next (r 2 - 624#64) 8 = 0#64)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro next ⟨stores, zero1, zero2⟩
  have header24 : ∀ q ∈ [(r 2 - 632#64, 24)], Span p.writable q.1 q.2 :=
    List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write)
  have midNext : Frozen p mid next := changes_frozen (p := p) stores header24
  have early' : Frozen p m next := changes_frozen (p := p)
    (show Changes [(r 2 - 4848#64, 4848)] m next by region)
    (List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))
  have below : H.Owned m (r 2 - 4848#64) 4848 :=
    taken_part (site.taken _ List.mem_cons_self)
      (show Part (r 2 - 4848#64, 4848) (scriptStack r) by region)
  have whole := Heap.same (H := H) changes (List.forall_mem_singleton.mpr below)
  have mine : H.Owned mid (r 2 - 632#64) 24 := by
    have : H.Owned m (r 2 - 632#64) 24 := taken_part (site.taken _ List.mem_cons_self)
      (show Part (r 2 - 632#64, 24) (scriptStack r) by region)
    exact fun i lt => whole.1 ▸ this i lt
  have stored := Heap.same (H := H) stores (List.forall_mem_singleton.mpr mine)
  refine leads_handed (leads_new (n := 40 * tx.body.inputs.val.length) heapCalls ?link ?stack
    ?size (by omega) ?small ?enough) keep fun q fin top saved2 kept2 grant same2 => ?after
  case link => rv_side
  case stack => rv_side
  case size =>
    simp only [↓readPut]
    rw [count, forty]
  case small =>
    unfold largeLimit
    omega
  case enough =>
    rw [stored.2.2]
    exact room
  simp only [↓readPut] at top saved2 kept2 grant ⊢
  have slots (a : Word) (n : Nat) (part : Part (a, n) (r 2 - 4848#64, 4848)) :
      H.Owned next a n := by
    have := taken_part below part
    exact fun i lt => stored.1 ▸ whole.1 ▸ this i lt
  have outside (a : Word) (n : Nat) (gap : Apart (r 2 - 4848#64, 4096) (a, n))
      (part : Part (a, n) (r 2 - 4848#64, 4848)) : Copy next fin a a n :=
    keeps_copy grant.keeps (slots a n part) (List.forall_mem_singleton.mpr (by
      rw [BitVec.sub_sub]
      exact gap))
  have atFin : ScriptSaved p lib cell r flags fin :=
    (saved1 next midNext stores).copied same2
      (outside (r 2 - 736#64) 8 (by region) (by region))
      (outside (r 2 - 720#64) 8 (by region) (by region))
      (outside (r 2 - 704#64) 8 (by region) (by region))
      (outside (r 2 - 644#64) 4 (by region) (by region))
      (outside (r 2 - 120#64) 120 (by region) (by region))
  have later : ∀ last, Changes [(r 2 - 632#64, 24)] fin last →
      ScriptSaved p lib cell r flags last ∧ Frozen p m last ∧ Frozen p mid last :=
    fun last written =>
      ⟨saved1' fin atFin last written,
        (early'.trans same2).trans (changes_frozen (p := p) written header24),
        (midNext.trans same2).trans (changes_frozen (p := p) written header24)⟩
  have mine' : H.Owned next (r 2 - 632#64) 24 := fun i lt => stored.1 ▸ mine i lt
  have still : Copy next fin (r 2 - 632#64) (r 2 - 632#64) 24 :=
    keeps_copy grant.keeps mine' (List.forall_mem_singleton.mpr (by
      rw [BitVec.sub_sub]
      exact apart_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl))
  have code' := (saved.code .checkInputScripts).frozen (midNext.trans same2)
  rv_run code' 2440
  rv_run code' 2492
  have object' := site.object.frozen (early'.trans same2)
  obtain ⟨begin', first', last', -, -⟩ := object'.inputs.rows
  have header' := object'.inputs.header.shown
  rv_run code' 1790
  have refl' : Changes [(r 2 - 632#64, 24)] fin fin := fun _ _ => rfl
  rv_run code' 1790
  rw [count, forty]
  refine leads_pause (known := fun last => Changes [(r 2 - 632#64, 24)] fin last ∧
    readLE last (r 2 - 632#64) 8 = q 10 ∧ readLE last (r 2 - 624#64) 8 = q 10 ∧
    readLE last (r 2 - 616#64) 8 = q 10 + BitVec.ofNat 64 (40 * tx.body.inputs.val.length))
    ⟨by region, by rv_fact, by rv_fact, by rv_fact; exact BitVec.add_comm _ _⟩ ?_
  rintro last ⟨written, low, high, limit'⟩
  obtain ⟨saved3, keptLast, framed⟩ := later last written
  have check3 : readLE last (r 2 - 728#64) 8 = r 2 - 384#64 :=
    (read_copied (changes_copy written (List.forall_mem_singleton.mpr (by region)))).trans
      ((read_copied (outside (r 2 - 728#64) 8 (by region) (by region))).trans
        ((read_copied (changes_copy stores (List.forall_mem_singleton.mpr (by region)))).trans
          check))
  have key3 : Copy mid last (r 2 - 608#64) (r 2 - 608#64) 32 := fun o lt =>
    (changes_copy written (List.forall_mem_singleton.mpr (by region)) o lt).trans
      ((outside (r 2 - 608#64) 32 (by region) (by region) o lt).trans
        (changes_copy stores (List.forall_mem_singleton.mpr (by region)) o lt))
  have object'' := site.object.frozen keptLast
  refine .done ⟨q 10, begin', rfl, ?_, ?_, ?_, ?_, saved3, low, high, limit', check3, framed,
    key3, next, fin, stores, grant, written⟩
  · exact regs.after (by dsimp only; rv_keeps)
  · dsimp only
    rv_fact
  · dsimp only
    rv_fact
  · have fixed24 := object'.inputs.header.2
    exact (read_copied (fixed_copy (changes_frozen (p := p) written header24)
      (fixed24.part (show Part (r 10, 8) (r 10, 24) by region)))).trans first'

end BtcLean.Impl.ISA.RV64.Chain
