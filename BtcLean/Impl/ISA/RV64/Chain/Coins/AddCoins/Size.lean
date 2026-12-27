import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Place
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
# The place for the script that `AddCoins` copies

Checked claims:

* `putPlace`: the function stores the outpoint, the amount and the size of the script. A
  script of more than 28 bytes gets a block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m m₀ mid heap : Memory}

private theorem vout_word :
    ((BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))).setWidth
    32).setWidth 64 = (madePoint tx i).vout.toBitVec.setWidth 64 := by
  have low : (madePoint tx i).vout.toBitVec = (BitVec.ofNat 64 i).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [madePoint]
  rw [low]
  generalize BitVec.ofNat 64 i = x
  bv_decide

private theorem low_word {n : Nat} (small : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem units_mono {a b : Nat} (le : a ≤ b) : units a ≤ units b := by
  unfold units
  omega

set_option maxRecDepth 65536 in
/-- The function has a place for the script. -/
theorem putPlace (cover : lib.Covers (heapLibrary H)) (site : PutSite V r tx coins height F m)
    (lt : i < tx.body.outputs.val.length) (step : Frozen p m mid)
    (mine : H.Owned mid (r 2 - 16688#64) 16688) (room : ∃ k, H.room mid (k + units scriptLimit))
    (regs : PutRegs tx i r u) (u22 : u 22 = baseFlag tx)
    (u19 : u 19 = BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)))
    (saved : PutSaved p lib cell r heap) (words : PutWords r height heap)
    (since : Since H [] [(r 2 - 16688#64, 16688)] 0 mid heap) (same : Frozen p mid heap)
    (txid : Spells (r 2 - 208#64) tx.txid.bytes heap) :
    Leads p lib ⟨coreRV64AddCoinsBase + 186#64, u, heap⟩
      (Reached (coreRV64AddCoinsBase + 272#64) fun q out => ∃ d src, q 10 = d ∧ q 15 = src ∧
        q 14 = src + BitVec.ofNat 64 tx.body.outputs.val[i].scriptPubKey.code.val.length ∧
        PutPlace p lib H cell r tx height i tx.body.outputs.val[i] mid d q out ∧
        BytesAt p src tx.body.outputs.val[i].scriptPubKey.code.val out) := by
  have stack := site.stack
  have short := site.short _ (List.getElem_mem lt)
  obtain ⟨⟨shown, fixed⟩, start, first, last, end_, rows⟩ :=
    (site.object.frozen (step.trans same)).outputs
  obtain ⟨⟨rowShown, rowFixed⟩, value, script⟩ := rows.at lt
  obtain ⟨-, limit, data, stored, text⟩ := script
  obtain ⟨n, length⟩ : ∃ n, tx.body.outputs.val[i].scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  rw [length] at short limit stored
  obtain ⟨z, small, size, place⟩ : ∃ z, z < 2 ^ 31 ∧
      readLE heap (start + BitVec.ofNat 64 (40 * i) + 36#64) 4 = BitVec.ofNat 64 z ∧
      (z = n ∧ n ≤ 28 ∧ start + BitVec.ofNat 64 (40 * i) + 8#64 = data ∨ z = n + 29 ∧
        readLE heap (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data) := by
    rw [show start + BitVec.ofNat 64 (40 * i) + 36#64 = start + BitVec.ofNat 64 (40 * i) + 8#64 +
      28#64 by rw [BitVec.add_assoc _ 8#64]; rfl]
    rcases stored with ⟨size, few, eq⟩ | ⟨size, ptr⟩
    · exact ⟨n, limit, size, .inl ⟨rfl, few, eq⟩⟩
    · exact ⟨n + 29, by unfold scriptLimit at short; omega, size, .inr ⟨rfl, ptr⟩⟩
  clear stored
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  have code' := saved.code .addCoins
  clear rows last
  rv_run code' 214
  rw [sext_word small]
  refine leads_pause (known := fun out =>
    Changes [(r 2 - 176#64, 4), (r 2 - 168#64, 36)] heap out ∧
      readLE out (r 2 - 176#64) 4 = (madePoint tx i).vout.toBitVec.setWidth 64 ∧
      readLE out (r 2 - 168#64) 8 = tx.body.outputs.val[i].value.toBitVec ∧
      readLE out (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 =
        readLE heap (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 ∧
      BytesAt p data tx.body.outputs.val[i].scriptPubKey.code.val out)
    ⟨by region, ?_, by rv_fact, by rv_fact, text⟩ ?_
  · have number := vout_word (tx := tx) (i := i)
    rv_fact
    rw [BitVec.ushiftRight_zero]
    exact number
  rintro out ⟨stores, vout, amount, pointer, text⟩
  rw [← pointer] at place
  have parts : ∀ q ∈ [(r 2 - 176#64, 4), (r 2 - 168#64, 36)], Part q (r 2 - 16688#64, 16688) := by
    simpa using ⟨by region, by region⟩
  have still : Frozen p heap out := changes_frozen (p := p) stores (by
    simpa using ⟨by region, by region⟩)
  replace saved := saved.copied still (changes_copy stores (by
    simpa using ⟨by region, by region⟩))
  replace words := words.copied (changes_copy stores (by simpa using ⟨by region, by region⟩))
  replace since : Since H [] [(r 2 - 16688#64, 16688)] 0 mid out :=
    since.trans (Since.changes stores fun q mem => taken_part (since.owned mine) (parts q mem))
      (by simp) fun q mem => .inl ⟨_, .head _, parts q mem⟩
  replace same := same.trans still
  have point : OutPointAt p (r 2 - 208#64) (madePoint tx i) out := by
    refine ⟨(show Owned p.readable p.writable 4 (r 2 - 208#64, 36) by region).toShown,
      txid.copied (changes_copy stores ?_), ?_⟩
    · have size : tx.txid.bytes.length = 32 := tx.txid.length_val
      rw [size]
      simpa using ⟨by region, by region⟩
    · rw [← vout]
      congr 1
      bv_decide
  clear stores vout pointer still txid value size
  have taken := since.owned mine
  -- The rest of the function changes the size, the pointer and three words of its own.
  have finish (d src : Word) (q : Nat → Word) (fin : Memory) (k : Nat)
      (more : Since H [] [(r 2 - 16688#64, 16688)] k out fin) (few : k ≤ units scriptLimit)
      (still : Frozen p out fin)
      (copy : ∀ x l, Part (x, l) (r 2 - 296#64, 296) → Apart (r 2 - 280#64, 24) (x, l) →
        Apart (r 2 - 160#64, 32) (x, l) → Copy out fin x x l)
      (bytes : BytesAt p src tx.body.outputs.val[i].scriptPubKey.code.val fin)
      (size : readLE fin (r 2 - 132#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29))
      (place : TempPlace p H (r 2 - 16688#64, 16688) mid (r 2 - 160#64) n d fin)
      (regs : PutRegs tx i r q) (q22 : q 22 = baseFlag tx) (q10 : q 10 = d) (q15 : q 15 = src)
      (q14 : q 14 = src + BitVec.ofNat 64 n) :
      Reached (coreRV64AddCoinsBase + 272#64) (fun q out => ∃ d src, q 10 = d ∧ q 15 = src ∧
        q 14 = src + BitVec.ofNat 64 tx.body.outputs.val[i].scriptPubKey.code.val.length ∧
        PutPlace p lib H cell r tx height i tx.body.outputs.val[i] mid d q out ∧
        BytesAt p src tx.body.outputs.val[i].scriptPubKey.code.val out)
        ⟨coreRV64AddCoinsBase + 272#64, q, fin⟩ := by
    refine ⟨rfl, d, src, q10, q15, by rw [length]; exact q14, ?_, bytes⟩
    constructor
    case regs => exact regs
    case u22 => exact q22
    case saved => exact saved.copied still (copy _ _ (by region) (by region) (by region))
    case words => exact words.copied (copy _ _ (by region) (by region) (by region))
    case since =>
      exact ((since.trans more (by simp) fun q mem => .inl ⟨q, mem, .refl⟩).less (by omega))
    case same => exact same.trans still
    case point => exact point.copied (copy _ _ (by region) (by region) (by region))
    case value =>
      have := copy (r 2 - 168#64) 8 (by region) (by region) (by region)
      rv_fact
    case size =>
      dsimp only
      rw [length]
      exact size
    case place =>
      dsimp only
      rw [length]
      exact place
  have code' := saved.code .addCoins
  rv_run code' 218 406
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · obtain ⟨rfl, few, eq⟩ : z = n ∧ n ≤ 28 ∧ start + BitVec.ofNat 64 (40 * i) + 8#64 = data :=
      place.elim id fun other => absurd yes (by omega)
    clear place
    subst eq
    rv_run code' 272
    rw [up_down (by omega), ← BitVec.add_assoc start]
    refine leads_pause (known := fun fin => Changes [(r 2 - 132#64, 4)] out fin ∧
      readLE fin (r 2 - 132#64) 4 = BitVec.ofNat 64 (if z ≤ 28 then z else z + 29) ∧
      BytesAt p _ tx.body.outputs.val[i].scriptPubKey.code.val fin) ⟨by region, ?_, text⟩ ?_
    · rw [ite_eq_left few]
      have low := low_word (n := z) (by omega)
      rv_fact
      rw [BitVec.ushiftRight_zero]
      exact low
    rintro fin ⟨stores, size, text⟩
    have part : Part (r 2 - 132#64, 4) (r 2 - 16688#64, 16688) := by region
    refine .done (finish (r 2 - 160#64) _ _ fin 0 ((Since.changes stores (by
      simpa using taken_part taken part)).parts (by simpa using part)) (Nat.zero_le _)
      (changes_frozen (p := p) stores (by simpa using by region))
      (fun x l _ _ gap => changes_copy stores (by
        simpa using (gap.symm.mono_right (by region)).symm)) text size
      (.inline (by region) few (by region) mine) ?_ (by rv_fact) (by rv_fact) (by rv_fact) ?_)
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · rv_fact
      rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc]
  · obtain ⟨rfl, ptr⟩ : z = n + 29 ∧
        readLE out (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data :=
      place.elim (fun other => absurd other.2.1 (by omega)) id
    clear place
    have less : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 29) +
        18446744073709551587#64)) = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 0#64)) = _
      rw [BitVec.add_zero]
      exact sext_word limit
    rv_run code' 510 232
    rw [less, toNat_small (by omega)]
    refine leads_pause (known := fun fin => Changes [(r 2 - 264#64, 8)] out fin ∧
      readLE fin (r 2 - 264#64) 8 = BitVec.ofNat 64 (n + 29) ∧
      readLE fin (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data ∧
      BytesAt p data tx.body.outputs.val[i].scriptPubKey.code.val fin)
      ⟨by region, by rv_fact, by rv_fact, text⟩ ?_
    clear code' text
    rintro mid₁ ⟨stores, kept₁, ptr₁, text⟩
    have part : Part (r 2 - 264#64, 8) (r 2 - 16688#64, 16688) := by region
    have still₁ := changes_frozen (p := p) stores (by simpa using by region)
    have more₁ := (Since.changes stores (by
      simpa using taken_part taken part)).parts (T := [(r 2 - 16688#64, 16688)]) (by simpa using
        part)
    have code' := (saved.code.frozen still₁) .addCoins
    have low := low_word (n := n) (by omega)
    refine leads_branch (fun few => ?_) fun long => ?_
    · rv_run code' 272
      refine leads_pause (known := fun fin => Changes [(r 2 - 132#64, 4)] mid₁ fin ∧
        readLE fin (r 2 - 132#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) ∧
        BytesAt p data tx.body.outputs.val[i].scriptPubKey.code.val fin) ⟨by region, ?_, text⟩ ?_
      · rw [ite_eq_left few]
        rv_fact
        rw [BitVec.ushiftRight_zero]
        exact low
      rintro fin ⟨stores₂, size, text⟩
      have both : Changes [(r 2 - 264#64, 8), (r 2 - 132#64, 4)] out fin :=
        (changes_parts stores (by simpa using .inl .refl)).trans
          (changes_parts stores₂ (by simpa using .inr .refl))
      have parts : ∀ q ∈ [(r 2 - 264#64, 8), (r 2 - 132#64, 4)],
        Part q (r 2 - 16688#64, 16688) := by simpa using ⟨by region, by region⟩
      refine .done (finish (r 2 - 160#64) data _ fin 0 ((Since.changes both fun q mem =>
        taken_part taken (parts q mem)).parts fun q mem => ⟨_, .head _, parts q mem⟩)
        (Nat.zero_le _) (changes_frozen (p := p) both (by simpa using ⟨by region, by region⟩))
        (fun x l _ one two => changes_copy both (by
          simpa using ⟨(one.symm.mono_right (by region)).symm,
            (two.symm.mono_right (by region)).symm⟩)) text size
        (.inline (by region) few (by region) mine) ?_ (by rv_fact) (by rv_fact) (by rv_fact) ?_)
      · constructor
        case kept => rv_keeps
        all_goals rv_fact
      · rv_fact
        exact BitVec.add_comm _ _
    · rv_run code'
      rw [up_down (by omega)]
      refine leads_pause (known := fun fin => Changes [(r 2 - 280#64, 24)] mid₁ fin ∧
        readLE fin (r 2 - 264#64) 8 = BitVec.ofNat 64 (n + 29) ∧
        readLE fin (r 2 - 272#64) 8 = BitVec.ofNat 64 n ∧
        readLE fin (r 2 - 276#64) 4 = BitVec.ofNat 64 n ∧
        BytesAt p data tx.body.outputs.val[i].scriptPubKey.code.val fin)
        ⟨by region, by rv_fact, by rv_fact, ?_, text⟩ ?_
      · rv_fact
        rw [BitVec.ushiftRight_zero]
        exact low
      clear code' text kept₁
      rintro mid₂ ⟨stores₂, kept₁, kept₂, kept₃, text⟩
      have both : Changes [(r 2 - 280#64, 24)] out mid₂ :=
        (changes_parts stores (by simpa using by region)).trans stores₂
      have part₂ : Part (r 2 - 280#64, 24) (r 2 - 16688#64, 16688) := by region
      have still₂ := changes_frozen (p := p) both (by simpa using by region)
      have more₂ := (Since.changes both (by simpa using taken_part taken part₂)).parts
        (T := [(r 2 - 16688#64, 16688)]) (by simpa using part₂)
      have ptr₂ : readLE mid₂ (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data := by rv_fact
      clear stores stores₂ still₁ more₁ ptr₁
      have host := saved.host.frozen still₂
      have code' := (saved.code.frozen still₂) .addCoins
      obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
      have enough : ∃ k, H.room mid₂ (k + units n) := by
        obtain ⟨k, all⟩ := room
        have less := units_mono short
        exact ⟨k, more₂.room _ (since.room _ (room_fewer (n := units scriptLimit - units n) (by
          rwa [show k + units n + 0 + 0 + (units scriptLimit - units n) = k + units scriptLimit by
            omega])))⟩
      have large : n ≤ largeLimit := short.trans (by decide)
      have some : 0 < n := by omega
      rv_heap (leads_malloc (n := n) cover) with q fin same₂ keeps _
      have grant : H.Grant [(r 2 - 304#64 - 4096#64, 4096)] mid₂ fin n (q 10) := by assumption
      rw [show r 2 - 304#64 - 4096#64 = r 2 - 4400#64 by rw [BitVec.sub_sub]; rfl] at grant
      obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
      rw [q10] at grant
      have nonzero := grant.nonzero
      have low₁ : Part (r 2 - 4400#64, 4096) (r 2 - 16688#64, 16688) := by region
      have copy₃ := (Since.grant grant).copy (a := r 2 - 280#64) (n := 24)
        (taken_part (more₂.owned taken) part₂) (by simpa using by region)
      have still₃ : Frozen p mid₂ fin := by assumption
      have code' := (saved.code.frozen (still₂.trans still₃)) .addCoins
      have ptr₃ : readLE fin (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data := by
        have part : Part (start + BitVec.ofNat 64 (40 * i) + 8#64, 8)
          (start + BitVec.ofNat 64 (40 * i), 40) := by region
        have := fixed_copy (a := start + BitVec.ofNat 64 (40 * i) + 8#64) (n := 8) still₃
          fun x hit => rowFixed x (part x hit)
        rv_fact
      rv_run code' 272
      refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
      rv_run code' 272
      refine leads_pause (known := fun last => Changes [(r 2 - 160#64, 32)] fin last ∧
        readLE last (r 2 - 160#64) 8 = d ∧
        readLE last (r 2 - 132#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) ∧
        BytesAt p data tx.body.outputs.val[i].scriptPubKey.code.val last)
        ⟨by region, by rv_fact, ?_, text⟩ ?_
      · rw [ite_eq_right long]
        have low := low_word (n := n + 29) (by omega)
        rv_fact
        rw [BitVec.ushiftRight_zero]
        exact low
      rintro last ⟨stores, link, size, text⟩
      have part₃ : Part (r 2 - 160#64, 32) (r 2 - 16688#64, 16688) := by region
      have still₄ := changes_frozen (p := p) stores (by simpa using by region)
      have got := (Since.grant grant).parts (T := [(r 2 - 16688#64, 16688)]) (by simpa using low₁)
      have own₂ := more₂.owned taken
      have own₃ := got.owned own₂
      have set_ := (Since.changes stores (by simpa using taken_part own₃ part₃)).parts
        (T := [(r 2 - 16688#64, 16688)]) (by simpa using part₃)
      have stay (q : Word × Nat) (mem : q ∈ [(r 2 - 16688#64, 16688)]) :
        (∃ s ∈ [(r 2 - 16688#64, 16688)], Part q s) ∨ Unused H out q := .inl ⟨q, mem, .refl⟩
      refine .done (finish d data _ last _ ((more₂.trans got (by simp) stay).trans set_ (by simp)
        stay) (by have := units_mono short; omega) ((still₂.trans still₃).trans still₄)
        (fun x l inside one two => ?_) text size
        (.block grant (since.trans more₂ (by simp) fun q mem => .inl ⟨q, mem, .refl⟩) (by omega)
          (by region) mine set_ link) ?_ (by rv_fact) (by rv_fact) (by rv_fact) ?_)
      · have first := changes_copy both (a := x) (n := l) (by simpa using one)
        have second := (Since.grant grant).copy (a := x) (n := l)
          (taken_part own₂ (inside.trans (by region)))
          (by simpa using (show Apart (r 2 - 4400#64, 4096) (r 2 - 296#64, 296) by
            region).mono_right inside)
        have third := changes_copy stores (a := x) (n := l) (by simpa using two)
        exact fun j lt => (third j lt).trans ((second j lt).trans (first j lt))
      · constructor
        case kept => rv_keeps
        all_goals rv_fact
      · rv_fact
        exact BitVec.add_comm _ _

end BtcLean.Impl.ISA.RV64.Chain
