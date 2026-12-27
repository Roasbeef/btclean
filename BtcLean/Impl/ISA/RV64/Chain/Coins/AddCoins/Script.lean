import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Place
import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The copy of a script in `AddCoins`

Checked claims:

* `putByte`: one round of the loop that copies the script.
* `putScript`: the function has the script in its frame or in the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b d src : Word} {tx : Tx} {x : TxOut} {coins : UtxoSet} {F : List (Word ×
    Nat)}
  {i height : Nat} {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem putByte {i n : Nat} (code : Linked p CoreCoinsRV64.image heap)
    (ready : MoveReady 15 10 12 p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64AddCoinsBase + 282#64, u, heap⟩
      (MoveRound 15 10 [2, 3, 4, 8, 9, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] d src
        (coreRV64AddCoinsBase + 282#64) (coreRV64AddCoinsBase + 298#64) n i u heap) := by
  obtain ⟨from_, to_, u15, u10, u12⟩ := ready
  have code' := code .addCoins
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 282 298
  rw [step, step]
  exact .done ⟨rfl, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The copy of the script. -/
theorem putScript (site : PutSite V r tx coins height F m)
    (small : x.scriptPubKey.code.val.length < 2 ^ 31)
    (text : BytesAt p src x.scriptPubKey.code.val heap)
    (at_ : PutPlace p lib H cell r tx height i x mid d u heap) (u10 : u 10 = d) (u15 : u 15 = src)
    (u14 : u 14 = src + BitVec.ofNat 64 x.scriptPubKey.code.val.length) :
    Leads p lib ⟨coreRV64AddCoinsBase + 272#64, u, heap⟩
      (Reached (coreRV64AddCoinsBase + 298#64) fun q out =>
        PutPlace p lib H cell r tx height i x mid d q out ∧
          TempScript p H (r 2 - 160#64) x.scriptPubKey.code.val d out) := by
  obtain ⟨regs, u22, saved, words, since, same, point, value, size, place⟩ := at_
  have stack := site.stack
  obtain ⟨⟨shown, fixed⟩, room, spells⟩ := id text
  have finish (q : Nat → Word) (out : Memory)
      (stores : Changes [(d, x.scriptPubKey.code.val.length)] heap out)
      (spells : Spells d x.scriptPubKey.code.val out) (regs : PutRegs tx i r q)
      (q22 : q 22 = baseFlag tx) : PutPlace p lib H cell r tx height i x mid d q out ∧
        TempScript p H (r 2 - 160#64) x.scriptPubKey.code.val d out := by
    have still := changes_frozen (p := p) stores (by simpa using place.own.write)
    have copy {a : Word} {k : Nat} (inside : Part (a, k) (r 2 - 16688#64, 16688))
        (gap : Apart (r 2 - 160#64, 28) (a, k)) : Copy heap out a a k :=
      changes_copy stores (by simpa using place.off inside gap)
    have step := Since.changes (H := H) stores (by simpa using place.used since)
    have size' : readLE out (r 2 - 132#64) 4 = readLE heap (r 2 - 132#64) 4 := by
      have := copy (a := r 2 - 132#64) (k := 4) (by region) (by region)
      rv_fact
    have place' := place.fill since stores
    refine ⟨⟨regs, q22, saved.copied still (copy (by region) (by region)),
      words.copied (copy (by region) (by region)), since.trans step (by simp) ?_,
      same.trans still, point.copied (copy (by region) (by region)), ?_, size'.trans size, place'⟩,
      place'.script ?_ spells⟩
    · simpa using place.part
    · have := copy (a := r 2 - 168#64) (k := 8) (by region) (by region)
      rv_fact
    · rw [show r 2 - 160#64 + 28#64 = r 2 - 132#64 by bv_decide]
      exact size'.trans size
  have gap : Apart (d, x.scriptPubKey.code.val.length) (src, x.scriptPubKey.code.val.length) := by
    have := place.own
    region
  have own := place.own
  have wrap := place.wrap
  have code' := saved.code .addCoins
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  rv_run code' 282 298
  by_cases empty : x.scriptPubKey.code.val = []
  · rw [ite_eq_left (by rw [empty]; exact BitVec.add_zero _)]
    refine reached (finish _ _ .refl (by rw [empty]; exact fun i lt => absurd lt (Nat.not_lt_zero
      i)) ?_ (by rv_fact))
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  have pos : 0 < x.scriptPubKey.code.val.length := List.length_pos_iff.mpr empty
  rw [ite_eq_right (ends_apart pos (by omega)), add_sub_cancel_word]
  refine (leads_moveBytes (x := 15) (y := 10) (z := 12)
    (regs := [2, 3, 4, 8, 9, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) pos (by decide)
    (fun i w now lt still ready => putByte (saved.code.frozen still) ready gap lt) shown spells
    gap own wrap (by rv_fact) (by rv_fact) (by rv_fact; exact BitVec.add_comm _ _)).mono ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  refine ⟨rfl, finish q out stores same ?_ ?_⟩
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
