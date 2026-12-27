import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Next
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Place
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinWord
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# The call that adds one coin in `AddCoins`

Checked claims:

* `putCode`: the word with the height and the coinbase flag.
* `putCall`: the function adds the coin of one output and frees what is left of its
  script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell d : Word} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i height : Nat} {m mid heap : Memory}

/-- The word with the height and the coinbase flag. -/
theorem putCode {v : Word} (high : height < 2 ^ 31)
    (low : v.setWidth 32 = (BitVec.ofNat 64 (2 * height)).setWidth 32) :
    ((baseFlag tx ||| v).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (coinCode (tx.blockProvenance height)) := by
  have small : BitVec.ofNat 64 height < 2147483648#64 := by
    rw [BitVec.lt_def, toNat_small (by omega)]
    exact high
  rw [code_word]
  rw [BitVec.ofNat_mul] at low
  change _ = 2#64 * BitVec.ofNat 64 height + if decide tx.Coinbase then 1#64 else 0#64
  unfold baseFlag
  generalize BitVec.ofNat 64 height = x at *
  by_cases yes : tx.Coinbase
  · simp only [yes, ite_true, decide_true]
    bv_decide
  · simp only [yes, ite_false, decide_false, Bool.false_eq_true]
    bv_decide

/-- The fields of the coin in the frame. -/
theorem putFields (a : Word) : a - 168#64 + 8#64 = a - 160#64 ∧
    a - 168#64 + 40#64 = a - 128#64 ∧ a - 168#64 + 36#64 = a - 132#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 65536 in
/-- One coin. -/
theorem putCall (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : PutSite V r tx coins height F m) (lt : i < tx.body.outputs.val.length)
    (now : Watching V (r 2 - 16688#64, 16688) (r 10) (putFirst coins tx height i) F m
      (putRoom V i) F' mid)
    (at_ : PutPlace p lib H cell r tx height i tx.body.outputs.val[i] mid d u heap)
    (script : TempScript p H (r 2 - 160#64) tx.body.outputs.val[i].scriptPubKey.code.val d heap) :
    Leads p lib ⟨coreRV64AddCoinsBase + 298#64, u, heap⟩ fun t =>
      PutBack V r tx coins height F m t ∨
        i + 1 < tx.body.outputs.val.length ∧ PutLoop V lib cell r tx coins height F m
          (i + 1) t := by
  have stack := site.stack
  obtain ⟨regs, u22, saved, words, since, same, point, value, size, place⟩ := at_
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  have code' := saved.code .addCoins
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 128#64, 4)] heap out ∧
    readLE out (r 2 - 128#64) 4 = BitVec.ofNat 64 (coinCode (tx.blockProvenance height)))
    ⟨by region, ?_⟩ ?_
  · have low : (readLE heap (r 2 - 288#64) 8).setWidth 32 =
        (BitVec.ofNat 64 (2 * height)).setWidth 32 := by
      rw [low_four, words.2]
    have code := putCode (tx := tx) site.high low
    rw [show r 2 - 288#64 = r 2 + 18446744073709551328#64 by bv_decide] at code
    rv_fact
    rw [BitVec.ushiftRight_zero]
    exact code
  rintro out ⟨stores, origin⟩
  have part : Part (r 2 - 128#64, 4) (r 2 - 16688#64, 16688) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have taken := since.owned now.mine
  have step := Since.changes (H := H) stores (by simpa using taken_part taken part)
  have copy {a : Word} {k : Nat} (gap : Apart (r 2 - 128#64, 4) (a, k)) : Copy heap out a a k :=
    changes_copy stores (by simpa using gap)
  replace saved := saved.copied still (copy (by region))
  replace words := words.copied (copy (by region))
  replace point := point.copied (copy (by region))
  have value : readLE out (r 2 - 168#64) 8 = tx.body.outputs.val[i].value.toBitVec := by
    have := copy (a := r 2 - 168#64) (k := 8) (by region)
    rv_fact
  have valid : ∀ b ∈ scriptBlock d tx.body.outputs.val[i].scriptPubKey.code.val.length,
      b.1 ≠ 0#64 ∧ Unused H mid b := by
    intro b mem
    obtain ⟨long, rfl⟩ := mem_block.mp mem
    obtain ⟨le, -⟩ | ⟨-, nonzero, -, -, new⟩ := place.place
    · omega
    · exact ⟨nonzero, new⟩
  have object : Part (r 2 - 160#64, 32) (r 2 - 16688#64, 16688) := by region
  replace script := script.after (taken_part taken object) step (by simpa using by region)
    (fun b mem => by simpa using ((valid b mem).2.apart (a := r 2 - 16688#64) (n := 16688)
      now.mine).symm.mono part) fun b mem => (valid b mem).1
  replace since := since.trans step (by simp) (by simpa using .inl part)
  replace same := same.trans still
  have viewTaken := V.taken now.view
  have mine := now.mine
  have fresh := now.fresh fun b mem => (valid b mem).2
  replace now := now.beside since same (by simpa using .refl)
  have own := now.mine
  clear stores step still copy taken since
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64AddCoinsBase + 318#64 := by subst regs'; rfl
  have w10 : w 10 = r 10 := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 208#64 := by subst regs'; rv_fact
  have w12 : w 12 = r 2 - 168#64 := by subst regs'; rv_fact
  have w13 : w 13 = baseFlag tx := by subst regs'; rv_fact
  have wregs : PutRegs tx i r w := by
    subst regs'
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear regs' regs u2 u8 u9 u18 u20 u21 u22 u23 u24 u25 u26 kept
  have w2 := wregs.u2
  have below : w 2 - 16384#64 = r 2 - 16688#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 16688#64, 16384) (r 2 - 16688#64, 16688) := by region
  have coinPart : Part (r 2 - 168#64, 48) (r 2 - 16688#64, 16688) := by region
  have pointPart : Part (r 2 - 208#64, 36) (r 2 - 16688#64, 16688) := by region
  have coin : TempCoin p H (r 2 - 168#64) (madeCoin tx height tx.body.outputs.val[i]) d out := by
    obtain ⟨at', at'', -⟩ := putFields (r 2)
    exact ⟨by region, taken_part own coinPart, value, site.amounts _ (List.getElem_mem lt),
      at' ▸ script, fun b mem => (valid b mem).1, at'' ▸ origin, site.high⟩
  have blockOff : ∀ b ∈ scriptBlock d tx.body.outputs.val[i].scriptPubKey.code.val.length,
      ∀ q ∈ F' ++ [(r 2 - 16688#64, 16688)], Apart q b := by
    intro b mem q inside
    refine Apart.symm ?_
    rcases List.mem_append.mp inside with inside | inside
    · exact (valid b mem).2.apart (a := q.1) (n := q.2) (viewTaken q inside)
    · obtain rfl := List.mem_singleton.mp inside
      exact (valid b mem).2.apart mine
  have more : putRoom V i + units scriptLimit + V.cost = putRoom V (i + 1) := by
    unfold putRoom
    rw [Nat.succ_mul]
    omega
  have most : putRoom V (i + 1) ≤ putRoom V tx.body.outputs.val.length :=
    Nat.mul_le_mul_right _ lt
  have call : AddCoinSite V w (putFirst coins tx height i) F' (madePoint tx i)
      (madeCoin tx height tx.body.outputs.val[i]) d out := by
    have stackPart (q : Word × Nat) (inside : q ∈ F' ++ [(r 2 - 16688#64, 16384)]) (x : Word)
        (k : Nat) (part : Part (x, k) (r 2 - 16688#64, 16688))
        (gap : Apart (r 2 - 16688#64, 16384) (x, k)) : Apart q (x, k) := by
      rcases List.mem_append.mp inside with inside | inside
      · exact (now.away q inside).mono_right part
      · obtain rfl := List.mem_singleton.mp inside
        exact gap
    refine { link := by rw [w1]; decide, stack := ?_, taken := ?_, off := ?_,
             view := by rw [w10]; exact now.view, point := by rw [w11]; exact point,
             still := .inr ?_, room := by rw [w10]; exact now.room site.room (more.trans_le most),
             object := by rw [w12]; exact coin, apart := ?_, block := ?_, small := ?_, fresh := ?_ }
    · rw [below]
      region
    · rw [below]
      exact taken_part own low
    · rw [below]
      exact fun f mem => (now.away f mem).mono_right low
    · rw [below, w11]
      exact ⟨taken_part own pointPart, fun q mem => stackPart q mem _ _ pointPart (by region)⟩
    · rw [below, w12]
      exact fun q mem => stackPart q mem _ _ coinPart (by region)
    · rw [below, w12]
      intro b mem q inside
      rcases List.mem_append.mp inside with inside | inside
      · exact blockOff b mem q (List.mem_append_left _ inside)
      · have whole := blockOff b mem _ (List.mem_append_right _ (.head _))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl
        · exact whole.mono low
        · exact whole.mono coinPart
    · have short := site.short _ (List.getElem_mem lt)
      unfold scriptLimit at short
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right short 29) (by decide)
    · intro _
      rw [w13, baseFlag]
      by_cases yes : tx.Coinbase
      · rw [ite_eq_left yes]
        exact .inl (by decide)
      · rw [putFirst_later (by have := site.count; omega) (Nat.le_refl _) lt]
        exact .inr (site.fresh yes i lt)
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine leads_addCall add now.same call keep ?_
  intro q fin F'' q2 kept' still step grown view left
  rw [below, w10, w12] at step
  rw [w12] at left
  rw [w10, ← putFirst_next lt] at view
  have copy {a : Word} {k : Nat} (inside : Part (a, k) (r 2 - 16688#64, 16688))
      (one : Apart (r 2 - 16688#64, 16384) (a, k)) (two : Apart (r 2 - 168#64, 48) (a, k)) :
      Copy out fin a a k := step.copy (taken_part own inside) fun q mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (mem | mem) | rfl | rfl
    · exact (now.away q mem).mono_right inside
    · exact ((blockOff q mem _ (List.mem_append_right _ (.head _))).symm.mono_right inside)
    · exact one
    · exact two
  replace saved := saved.copied still (copy (by region) (by region) (by region))
  replace words := words.copied (copy (by region) (by region) (by region))
  replace now := now.absorb fresh step still grown view (by simpa using ⟨low, coinPart⟩)
  rw [show putRoom V i + (units scriptLimit + 0) + V.cost = putRoom V (i + 1) from more] at now
  have regs : PutRegs tx i r q := by
    obtain ⟨w2, w8, w9, w18, w20, w21, w23, w24, w25, w26, kept⟩ := wregs
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  rw [w1]
  clear step grown view call copy keep slot slotFixed slotValue guard guardFixed kept' q2 w1 w10 w11
    w12 w13 w2 wregs below coin point value script origin own mine viewTaken blockOff
  obtain ⟨at₁, -, at₂⟩ := putFields (r 2)
  unfold CoinLeft at left
  rw [at₁, at₂] at left
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  have code' := saved.code .addCoins
  rcases left with ⟨k, short, size⟩ | ⟨k, small, long, size, b, mem, ptr, live, off⟩
  · rv_run code' 326 424
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine putNext site lt ?_ saved words now
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  · rv_run code' 326 424
    rw [sext_word small, toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (show 28 < k from long) no
    rv_run code'
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
    replace now := fun _ : Unit => now
    replace saved := fun _ : Unit => saved
    rv_heap (leads_free (n := b.2) cover) with q₂ last same₂ keeps _
    have release : H.Release [(r 2 - 304#64 - 4096#64, 4096)] fin last b.1 b.2 := by assumption
    rw [show r 2 - 304#64 - 4096#64 = r 2 - 4400#64 by rw [BitVec.sub_sub]; rfl] at release
    have still : Frozen p fin last := by assumption
    have low₂ : Part (r 2 - 4400#64, 4096) (r 2 - 16688#64, 16688) := by region
    have since := Since.release release
    have some : 0 < b.2 := by
      obtain ⟨long, rfl⟩ := mem_block.mp mem
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) long
    have after := (now ()).release (B := [(b.1, b.2)]) (fun x own out => outside_iff.mpr
      fun c inside => by
        obtain rfl := List.mem_singleton.mp inside
        exact outside_iff.mp (fresh x own out) b mem) (by simpa using some) (by simpa using off)
      since still (by simpa using low₂)
    have away : Apart b (r 2 - 16688#64, 16688) := fresh.apart site.taken site.off b mem
    have copy {a : Word} {k : Nat} (inside : Part (a, k) (r 2 - 16688#64, 16688))
        (gap : Apart (r 2 - 4400#64, 4096) (a, k)) : Copy fin last a a k :=
      keeps_copy since.keeps (taken_part (now ()).mine inside)
        (by simpa using ⟨away.mono_right inside, gap⟩)
    have saved₂ := (saved ()).copied still (copy (by region) (by region))
    have code' := saved₂.code .addCoins
    rv_run code' 326
    refine putNext site lt ?_ saved₂ (words.copied (copy (by region) (by region))) after
    constructor
    case kept => rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
