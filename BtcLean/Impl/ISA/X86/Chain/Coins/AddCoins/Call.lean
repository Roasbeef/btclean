import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Rule
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinWord
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Copy
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Next

/-!
# The call that adds one coin in `AddCoins` on x86-64

Checked claims:

* `putCall`: the function adds the coin of one output and frees what is left of its
  script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (keeps_copy OutPointAt Since Spread TempCoin TempScript Unused
  Watching add_sub_cancel_word baseFlag changes_copy changes_frozen coinBlock coinCode code_word
  madeCoin madePoint mem_block putFirst putFirst_later putFirst_next putRoom scriptBlock
  scriptLimit spells_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i height : Nat} {m₀ m heap : Memory} {d : Word}

/-- The lowest bit of a number of four bytes is the lowest bit of its first byte. -/
private theorem low_bit (M : Memory) (a v : Word) :
    (readLE (Btcd.RiscV.storeLE 1 M a v) a 4).setWidth 32 &&& 1#32 = v.setWidth 32 &&& 1#32 := by
  have byte : (Btcd.RiscV.storeLE 1 M a v) a = v.setWidth 8 := by
    simp [Btcd.RiscV.storeLE]
  have bit : (readLE (Btcd.RiscV.storeLE 1 M a v) a 4).getLsbD 0 = v.getLsbD 0 := by
    rw [readLE_bit _ _ (by decide)]
    simp [byte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases j with
  | zero => simpa [← BitVec.getLsbD_eq_getElem] using bit
  | succ j => simp

/-- The word with the height and the coinbase flag, as the function builds it in the old
byte of the frame. -/
private theorem code_bits {x old v : Word} (small : x < 2147483648#64)
    (flag : v = 0#64 ∨ v = 1#64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 old &&& 4294967294#32 ||| BitVec.setWidth 32 v)))) &&& 1#32 |||
          BitVec.setWidth 32 (x + x)))) = 2#64 * x + v := by
  rcases flag with rfl | rfl <;> bv_decide

set_option maxRecDepth 65536 in
/-- One coin. -/
theorem putCall (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (add : AddsCoins V lib fs m₀) (site : PutSite V r tx coins height F m₀)
    (lt : i < tx.body.outputs.val.length)
    (now : Watching V (r 4 - 4760#64, 4760) (r 7) (putFirst coins tx height i) F m₀
      (putRoom V i) F' m)
    (at_ : PutCopied p fs H r tx height i tx.body.outputs.val[i] m₀ m d u heap) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 384#64, u, g, heap, fs⟩ fun t =>
      PutBack V r f fs tx coins height F m₀ t ∨
        i + 1 < tx.body.outputs.val.length ∧ PutLoop V fs r tx coins height F m₀ (i + 1) t := by
  have stack := site.stack
  have object := site.object
  obtain ⟨⟨u4, u3, u5, u12, u13, u14, u15, df⟩, u8, saved, since, same, value, script, valid⟩ :=
    at_
  have code' := saved.code .addCoins
  have frozen := now.same.trans same
  obtain ⟨shown, fixed⟩ := object.object.user
  have txid := (object.frozen frozen).txid
  have mine := since.owned now.mine
  have number : (((BitVec.ofNat 64 i).setWidth 32).setWidth 64) =
      (madePoint tx i).vout.toBitVec.setWidth 64 := by
    have small : (madePoint tx i).vout.toBitVec = (BitVec.ofNat 64 i).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [madePoint]
    rw [small]
  x_run code' 471
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 256#64, 8), (r 4 - 168#64, 36), (r 4 - 80#64, 4)] heap out ∧
    readLE out (r 4 - 256#64) 8 = 6953916#64 ∧
    (∀ k < 4, readLE out (r 4 - 168#64 + BitVec.ofNat 64 (8 * k)) 8 =
      readLE heap (r 6 + 57#64 + BitVec.ofNat 64 (8 * k)) 8) ∧
    readLE out (r 4 - 136#64) 4 = (madePoint tx i).vout.toBitVec.setWidth 64 ∧
    readLE out (r 4 - 80#64) 4 = BitVec.ofNat 64 (coinCode (tx.blockProvenance height)))
    ⟨by region, by x_fact, ?_, ?_, ?_⟩ ?_
  · intro k small
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> x_fact
  · x_fact
    rw [BitVec.ushiftRight_zero, number]
    exact congrArg (BitVec.setWidth 64) (BitVec.setWidth_setWidth_of_le _ (by decide))
  · x_fact
    rw [BitVec.ushiftRight_zero, low_bit, code_word]
    have same : (if decide tx.Coinbase then 1#64 else 0#64 : Word) = baseFlag tx := by
      unfold baseFlag
      by_cases yes : tx.Coinbase <;> simp [yes]
    have flag : baseFlag tx = 0#64 ∨ baseFlag tx = 1#64 := by
      unfold baseFlag
      split
      · exact .inr rfl
      · exact .inl rfl
    have high := site.high
    have small : BitVec.ofNat 64 height < 2147483648#64 := by
      rw [BitVec.lt_def, toNat_small (by omega)]
      exact high
    change _ = 2#64 * BitVec.ofNat 64 height + if decide tx.Coinbase then 1#64 else 0#64
    rw [same]
    exact code_bits small flag
  rintro out ⟨stores, ret, words, vout, origin⟩
  have ⟨_, _, keep, _, _⟩ := host
  have part : ∀ q ∈ [(r 4 - 256#64, 8), (r 4 - 168#64, 36), (r 4 - 80#64, 4)],
      Part q (r 4 - 4760#64, 4760) := by simpa using ⟨by region, by region, by region⟩
  have still : Frozen (user p) heap out := changes_frozen (p := user p) stores (by
    simpa using ⟨by region, by region, by region⟩)
  have taken := since.owned now.mine
  have step := Since.changes (H := H) stores fun q mem => taken_part taken (part q mem)
  have copy {a : Word} {k : Nat} (one : Apart (r 4 - 256#64, 8) (a, k))
      (two : Apart (r 4 - 168#64, 36) (a, k)) (three : Apart (r 4 - 80#64, 4) (a, k)) :
      Copy heap out a a k := changes_copy stores (by simpa using ⟨one, two, three⟩)
  replace saved : PutSaved p fs r m₀ out :=
    saved.copied host still (copy (by region) (by region) (by region))
  have value' : readLE out (r 4 - 120#64) 8 = tx.body.outputs.val[i].value.toBitVec :=
    (read_copied (copy (by region) (by region) (by region))).trans value
  have frozen' : Frozen (user p) m₀ out := frozen.trans still
  have same' : Frozen (user p) m out := same.trans still
  have point : OutPointAt (user p) (r 4 - 168#64) (madePoint tx i) out := by
    have size : (madePoint tx i).txid.bytes.length = 32 := tx.txid.length_val
    refine ⟨show Owned (reads p) (writes p) 4 (r 4 - 168#64, 36) by region |>.toShown,
      spells_copy txid (by rw [size]; exact RV64.Go.copy_words (n := 4) words), ?_⟩
    rwa [show r 4 - 168#64 + 32#64 = r 4 - 136#64 by bv_omega]
  have objectPart : Part (r 4 - 112#64, 32) (r 4 - 4760#64, 4760) := by region
  have coinPart : Part (r 4 - 120#64, 48) (r 4 - 4760#64, 4760) := by region
  have pointPart : Part (r 4 - 168#64, 36) (r 4 - 4760#64, 4760) := by region
  have script' : TempScript (user p) H (r 4 - 112#64)
      tx.body.outputs.val[i].scriptPubKey.code.val d out :=
    script.after (taken_part taken objectPart) step (by
      simpa using ⟨by region, by region, by region⟩) (fun b mem q inside =>
      ((valid b mem).2.apart (a := r 4 - 4760#64) (n := 4760) now.mine).symm.mono
        (part q inside)) fun b mem => (valid b mem).1
  have since' : Since H [] [(r 4 - 4760#64, 4760)] (units scriptLimit) m out :=
    since.trans step (by simp) fun q mem => .inl ⟨_, .head _, part q mem⟩
  have viewTaken := V.taken now.view
  have mine' := now.mine
  have wholeM : H.Owned m (r 4 - 4760#64) 4768 := now.step.owned site.taken site.off
  have fresh := now.fresh fun b mem => (valid b mem).2
  replace now := now.beside since' same' (by simpa using .refl)
  have own := now.mine
  have coin : TempCoin (user p) H (r 4 - 120#64) (madeCoin tx height tx.body.outputs.val[i]) d
      out := by
    refine ⟨show Owned (reads p) (writes p) 8 (r 4 - 120#64, 48) by region,
      taken_part own coinPart, value', site.amounts _ (List.getElem_mem lt), ?_,
      fun b mem => (valid b mem).1, ?_, site.high⟩
    · rw [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega]
      exact script'
    · rw [show r 4 - 120#64 + 40#64 = r 4 - 80#64 by bv_omega]
      exact origin
  have blockOff : ∀ b ∈ scriptBlock d tx.body.outputs.val[i].scriptPubKey.code.val.length,
      ∀ q ∈ F' ++ [(r 4 - 4760#64, 4760)], Apart q b := by
    intro b mem q inside
    refine Apart.symm ?_
    rcases List.mem_append.mp inside with inside | inside
    · exact (valid b mem).2.apart (a := q.1) (n := q.2) (viewTaken q inside)
    · obtain rfl := List.mem_singleton.mp inside
      exact (valid b mem).2.apart mine'
  have more : putRoom V i + units scriptLimit + V.cost = putRoom V (i + 1) := by
    unfold putRoom
    rw [Nat.succ_mul]
    omega
  have most : putRoom V (i + 1) ≤ putRoom V tx.body.outputs.val.length :=
    Nat.mul_le_mul_right _ lt
  suffices enter : ∀ (w : Nat → Word) (g' : Flags), w 4 = r 4 - 256#64 → w 7 = r 7 →
      w 6 = r 4 - 168#64 → w 2 = r 4 - 120#64 → (w 1).setWidth 8 = (baseFlag tx).setWidth 8 →
      Forward w → Keeps Wide.saved w u →
      Leads p lib ⟨coreAMD64AddCoinBase, w, g', out, fs⟩ (fun t =>
        PutBack V r f fs tx coins height F m₀ t ∨ i + 1 < tx.body.outputs.val.length ∧
          PutLoop V fs r tx coins height F m₀ (i + 1) t) by
    refine enter _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals x_fact
    unfold baseFlag
    split <;> rfl
  intro w g' w4 w7 w6 w2 w1 wdf wkept
  have low : Part (r 4 - 4760#64, 4504) (r 4 - 4760#64, 4760) := by region
  have stackPart : ∀ q ∈ F' ++ [(r 4 - 4760#64, 4512)], ∀ x k,
      Part (x, k) (r 4 - 4760#64, 4760) → Apart (r 4 - 4760#64, 4512) (x, k) →
        Apart q (x, k) := by
    intro q inside x k part gap
    rcases List.mem_append.mp inside with inside | inside
    · exact (now.away q inside).mono_right part
    · obtain rfl := List.mem_singleton.mp inside
      exact gap
  have below : w 4 - BitVec.ofNat 64 4504 = r 4 - 4760#64 := by rw [w4]; bv_omega
  have site' : AddCoinSite V w (putFirst coins tx height i) F' (madePoint tx i)
      (madeCoin tx height tx.body.outputs.val[i]) d out := by
    refine { link := by rw [w4, ret]; simp only [canonical_literal, Nat.reducePow,
                 Nat.reduceLT], df := wdf, stack := ?_, top := ?_, taken := ?_,
             off := ?_, view := by rw [w7]; exact now.view,
             point := by rw [w6]; exact point, still := .inr ?_,
             room := by rw [w7]; exact now.room site.room (more.trans_le most),
             object := by rw [w2]; exact coin, apart := ?_, block := ?_, small := ?_,
             fresh := ?_ }
    · rw [below]
      region
    · rw [w4]
      region
    · rw [below]
      exact taken_part own (show Part (r 4 - 4760#64, 4512) (r 4 - 4760#64, 4760) by region)
    · rw [below]
      exact fun q mem => (now.away q mem).mono_right (by region)
    · rw [below, w6]
      exact ⟨taken_part own pointPart, fun q mem => stackPart q mem _ _ pointPart (by region)⟩
    · rw [below, w2]
      exact fun q mem => stackPart q mem _ _ coinPart (by region)
    · rw [below, w2]
      intro b mem q inside
      rcases List.mem_append.mp inside with inside | inside
      · exact blockOff b mem q (List.mem_append_left _ inside)
      · have whole := blockOff b mem _ (List.mem_append_right _ (.head _))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl
        · exact whole.mono (by region)
        · exact whole.mono coinPart
    · have short := site.short _ (List.getElem_mem lt)
      unfold scriptLimit at short
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right short 29) (by decide)
    · intro _
      rw [w1, baseFlag]
      by_cases yes : tx.Coinbase
      · rw [ite_eq_left yes]
        exact .inl (by decide)
      · rw [putFirst_later (by have := site.count; omega) (Nat.le_refl _) lt]
        exact .inr (site.fresh yes i lt)
  refine leads_addCall add frozen' site' keep ?_
  intro q g₂ heap₂ F'' q4 qkept qdf still₂ step grown view left
  rw [w4, ret]
  rw [below, w2, w7] at step
  rw [w2] at left
  rw [w7, ← putFirst_next lt] at view
  replace q4 : q 4 = r 4 - 248#64 := by rw [q4, w4]; bv_omega
  have whole : H.Owned out (r 4 - 4760#64) 4768 := now.step.owned site.taken site.off
  have far := now.grown.apart (a := r 4 - 4760#64) (n := 4768) site.taken site.off
  have copy {a : Word} {k : Nat} (inside : Part (a, k) (r 4 - 4760#64, 4768))
      (one : Apart (r 4 - 4760#64, 4504) (a, k)) (two : Apart (r 4 - 120#64, 48) (a, k)) :
      Copy out heap₂ a a k := step.copy (taken_part whole inside) fun q' mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (mem | mem) | rfl | rfl
    · exact (far q' mem).mono_right inside
    · exact ((valid q' mem).2.apart wholeM).mono_right inside
    · exact one
    · exact two
  replace saved := saved.copied host still₂ (copy (by region) (by region) (by region))
  replace now := now.absorb fresh step still₂ grown view (by simpa using ⟨low, coinPart⟩)
  rw [more] at now
  have regs : PutRegs tx height i r q := by
    have keeps : Keeps Wide.saved q u := fun j mem => (qkept j mem).trans (wkept j mem)
    exact ⟨q4, (keeps 3 (by decide)).trans u3, (keeps 5 (by decide)).trans u5,
      (keeps 12 (by decide)).trans u12, (keeps 13 (by decide)).trans u13,
      (keeps 14 (by decide)).trans u14, by rw [keeps 15 (by decide)]; exact u15, qdf⟩
  have code' := saved.code .addCoins
  have at1 : r 4 - 120#64 + 36#64 = r 4 - 84#64 := by bv_omega
  have at2 : r 4 - 120#64 + 8#64 = r 4 - 112#64 := by bv_omega
  unfold RV64.Chain.CoinLeft at left
  rw [at1, at2] at left
  rcases left with ⟨k, short, size'⟩ | ⟨k, small, long, size', b, mem, ptr, live, off⟩
  · x_run code' 486
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    exact putNext host site lt regs saved now
  · x_run code' 486
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd long no
    obtain ⟨u4', u3', u5', u12', u13', u14', u15', df'⟩ := id regs
    x_run code' 486
    refine leads_pause (known := fun mid => Changes [(r 4 - 256#64, 8)] heap₂ mid ∧
      readLE mid (r 4 - 256#64) 8 = 6954061#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores', ret'⟩
    have whole₂ : H.Owned heap₂ (r 4 - 4760#64) 4768 := now.step.owned site.taken site.off
    have part : Part (r 4 - 256#64, 8) (r 4 - 4760#64, 4768) := by region
    obtain ⟨-, block, -⟩ := Heap.same (H := H) stores'
      (List.forall_mem_singleton.mpr (taken_part whole₂ part))
    have liveMid : H.block mid b.1 b.2 := by rw [block]; exact live
    have still : Frozen (user p) heap₂ mid := changes_frozen (p := user p) stores'
      (by simpa using by region)
    replace now := now.beside (Since.changes stores' (by simpa using taken_part whole₂ part))
      still (by simpa using by region)
    replace saved := saved.copied host still (changes_copy stores' (by simpa using by region))
    clear stores' block
    x_heap (leads_free (H := H) (n := b.2) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547264#64 = r 4 - 4352#64 by bv_omega] at release
    have low₂ : Part (r 4 - 4352#64, 4096) (r 4 - 4760#64, 4760) := by region
    have some : 0 < b.2 := by
      obtain ⟨over, rfl⟩ := mem_block.mp mem
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) over
    have after := now.release (B := [(b.1, b.2)]) (fun x own out => outside_iff.mpr
      fun c inside => by
        obtain rfl := List.mem_singleton.mp inside
        exact outside_iff.mp (fresh x own out) b mem) (by simpa using some)
      (by simpa using off) (Since.release release) same (by simpa using low₂)
    have away : Apart b (r 4 - 4760#64, 4768) := (valid b mem).2.apart wholeM
    have guard : Part (r 4 - 64#64, 72) (r 4 - 4760#64, 4768) := by region
    have saved₂ := saved.copied host same (keeps_copy (Since.release release).keeps
      (taken_part (now.step.owned site.taken site.off) guard)
      (by simpa using ⟨away.mono_right guard, show Apart (r 4 - 4352#64, 4096)
        (r 4 - 64#64, 72) by region⟩))
    have code'' := saved₂.code .addCoins
    have top : w 4 = r 4 - 248#64 := by
      have : w 4 = r 4 + 18446744073709551368#64 := by assumption
      rw [this]
      bv_omega
    x_run code'' 486
    refine putNext host site lt ?_ saved₂ (by simpa only [Nat.add_zero] using after)
    have kept₃ : Keeps Wide.saved w q := fun j mem => by
      have keep : Keeps Wide.saved w (put (put q 7 b.1) 4 (r 4 + 18446744073709551360#64)) := by
        assumption
      refine (keep j mem).trans ?_
      simp only [Wide.saved, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have df₃ : Forward w := by assumption
    exact ⟨top, (kept₃ 3 (by decide)).trans u3', (kept₃ 5 (by decide)).trans u5',
      (kept₃ 12 (by decide)).trans u12', (kept₃ 13 (by decide)).trans u13',
      (kept₃ 14 (by decide)).trans u14', by rw [kept₃ 15 (by decide)]; exact u15', df₃⟩

end BtcLean.Impl.ISA.X86.Chain
