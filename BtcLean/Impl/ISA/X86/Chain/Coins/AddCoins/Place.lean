import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Regs
import BtcLean.Impl.ISA.X86.Chain.MallocCalls

/-!
# The place for a script in `AddCoins` on x86-64

The function clears the coin object in its frame, copies the amount and finds a place
for the script. A short script has its place in the object. A longer one has a new block.

Checked claims:

* `putPlace`: the function arrives at the copy loop with a source and a place.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Since TempPlace Unused add_sub_cancel_word baseFlag
  changes_copy changes_frozen changes_parts fixed_copy room_fewer scriptLimit sext_word taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {g : Flags} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m₀ m heap : Memory}

/-- The function has the source of the script at `src` and a place `d` for it. The round
started in the memory `m`. -/
structure PutPlace (p : Permissions) (fs : Word) (H : Heap (UserData p)) (r : Nat → Word) (tx : Tx)
    (height i : Nat) (x : TxOut) (m₀ m : Memory) (d src : Word) (u : Nat → Word)
    (heap : Memory) : Prop extends PutRegs tx height i r u where
  /-- The coinbase flag for the call. -/
  u8 : u 8 = baseFlag tx
  /-- The end of the source. -/
  u1 : u 1 = src + BitVec.ofNat 64 x.scriptPubKey.code.val.length
  /-- The source. -/
  u2 : u 2 = src
  /-- The place. -/
  u6 : u 6 = d
  /-- The frame. -/
  saved : PutSaved p fs r m₀ heap
  /-- What has changed in this round. -/
  since : Since H [] [(r 4 - 4760#64, 4760)] (units scriptLimit) m heap
  /-- Only writable bytes have changed. -/
  same : Frozen (user p) m heap
  /-- The amount. -/
  value : readLE heap (r 4 - 120#64) 8 = x.value.toBitVec
  /-- The size field of the script. -/
  size : readLE heap (r 4 - 84#64) 4 =
    BitVec.ofNat 64 (if x.scriptPubKey.code.val.length ≤ 28 then x.scriptPubKey.code.val.length
      else x.scriptPubKey.code.val.length + 29)
  /-- The place. -/
  place : TempPlace (user p) H (r 4 - 4760#64, 4760) m (r 4 - 112#64)
    x.scriptPubKey.code.val.length d heap
  /-- The bytes of the script. -/
  source : BytesAt (user p) src x.scriptPubKey.code.val heap

set_option maxRecDepth 65536 in
/-- The function has a place for the script. -/
theorem putPlace (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : PutSite V r tx coins height F m₀) (lt : i < tx.body.outputs.val.length)
    (first : Frozen (user p) m₀ m) (regs : PutRegs tx height i r u)
    (saved : PutSaved p fs r m₀ m) (whole : H.Owned m (r 4 - 4760#64) 4768)
    (room : ∃ k, H.room m (k + units scriptLimit)) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 104#64, u, g, m, fs⟩
      (Reached (coreAMD64AddCoinsBase + 355#64) fs fun q out => ∃ d src,
        PutPlace p fs H r tx height i tx.body.outputs.val[i] m₀ m d src q out) := by
  obtain ⟨u4, u3, u5, u12, u13, u14, u15, df⟩ := regs
  have mine : H.Owned m (r 4 - 4760#64) 4760 := taken_part whole (by region)
  have stack := site.stack
  have short := site.short _ (List.getElem_mem lt)
  obtain ⟨header, start, head, last, end_, rows⟩ := (site.object.frozen first).outputs
  obtain ⟨shown, fixed⟩ := header.user
  obtain ⟨record, value, script⟩ := rows.at lt
  obtain ⟨rowShown, rowFixed⟩ := record.user
  obtain ⟨-, limit, data, stored, text⟩ := script
  obtain ⟨n, length⟩ : ∃ n, tx.body.outputs.val[i].scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  rw [length] at short limit stored
  obtain ⟨z, small, size, place⟩ : ∃ z, z < 2 ^ 31 ∧
      readLE m (start + BitVec.ofNat 64 (40 * i) + 36#64) 4 = BitVec.ofNat 64 z ∧
      (z = n ∧ n ≤ 28 ∧ start + BitVec.ofNat 64 (40 * i) + 8#64 = data ∨ z = n + 29 ∧
        readLE m (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data) := by
    rw [show start + BitVec.ofNat 64 (40 * i) + 36#64 = start + BitVec.ofNat 64 (40 * i) + 8#64 +
      28#64 by rw [BitVec.add_assoc _ 8#64]; rfl]
    rcases stored with ⟨size, few, eq⟩ | ⟨size, ptr⟩
    · exact ⟨n, limit, size, .inl ⟨rfl, few, eq⟩⟩
    · exact ⟨n + 29, by unfold scriptLimit at short; omega, size, .inr ⟨rfl, ptr⟩⟩
  clear stored
  have code' := saved.code .addCoins
  x_run code' 194
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · exact absurd u15 no
  x_run code' 576 250
  have row : (BitVec.ofNat 64 i + BitVec.ofNat 64 i <<< 2) <<< 3 = BitVec.ofNat 64 (40 * i) := by
    rw [BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 i = x
    bv_decide
  have flag : ((baseFlag tx).setWidth 8).setWidth 64 = baseFlag tx := by
    unfold baseFlag
    split <;> rfl
  have low32 : ((BitVec.ofNat 64 z).setWidth 32).toNat = z := by
    rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [row, flag, low32]
  refine leads_pause (known := fun mid => Changes [(r 4 - 120#64, 36)] m mid ∧
    readLE mid (r 4 - 120#64) 8 = tx.body.outputs.val[i].value.toBitVec ∧
    BytesAt (user p) data tx.body.outputs.val[i].scriptPubKey.code.val mid)
    ⟨by region, by x_fact, text⟩ ?_
  clear value code'
  rintro mid ⟨stores, value, text⟩
  have part : Part (r 4 - 120#64, 36) (r 4 - 4760#64, 4760) := by region
  have still : Frozen (user p) m mid := changes_frozen (p := user p) stores (by
    simpa using by region)
  replace saved := saved.copied host still (changes_copy stores (by simpa using by region))
  have since : Since H [] [(r 4 - 4760#64, 4760)] 0 m mid :=
    (Since.changes stores (by simpa using taken_part mine part)).parts (by simpa using part)
  have rowCopy : Copy m mid (start + BitVec.ofNat 64 (40 * i)) (start + BitVec.ofNat 64 (40 * i))
      40 := fixed_copy (p := user p) still rowFixed
  replace size : readLE mid (start + BitVec.ofNat 64 (40 * i) + 36#64) 4 = BitVec.ofNat 64 z := by
    x_fact
  replace place : z = n ∧ n ≤ 28 ∧ start + BitVec.ofNat 64 (40 * i) + 8#64 = data ∨ z = n + 29 ∧
      readLE mid (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data := by
    refine place.imp id fun ⟨eq, ptr⟩ => ⟨eq, ?_⟩
    x_fact
  have taken := since.owned mine
  clear stores rowCopy
  -- The rest of the function writes the size field, its spills and the place.
  have finish (d src : Word) (q : Nat → Word) (g : Flags) (fin : Memory) (k : Nat)
      (more : Since H [] [(r 4 - 4760#64, 4760)] k mid fin) (few : k ≤ units scriptLimit)
      (still' : Frozen (user p) mid fin)
      (frame : Copy mid fin (r 4 - 64#64) (r 4 - 64#64) 72)
      (kept : Copy mid fin (r 4 - 120#64) (r 4 - 120#64) 8)
      (bytes : BytesAt (user p) src tx.body.outputs.val[i].scriptPubKey.code.val fin)
      (size : readLE fin (r 4 - 84#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29))
      (place : TempPlace (user p) H (r 4 - 4760#64, 4760) m (r 4 - 112#64) n d fin)
      (regs : PutRegs tx height i r q) (q8 : q 8 = baseFlag tx) (q6 : q 6 = d) (q2 : q 2 = src)
      (q1 : q 1 = src + BitVec.ofNat 64 n) :
      Leads p lib ⟨coreAMD64AddCoinsBase + 355#64, q, g, fin, fs⟩
        (Reached (coreAMD64AddCoinsBase + 355#64) fs fun q out => ∃ d src,
          PutPlace p fs H r tx height i tx.body.outputs.val[i] m₀ m d src q out) := by
    refine reached ⟨d, src, regs, q8, by rw [length]; exact q1, q2, q6,
      saved.copied host still' frame, ?_, still.trans still', ?_, by rw [length]; exact size,
      by rw [length]; exact place, bytes⟩
    · exact (since.trans more (by simp) fun q mem => .inl ⟨q, mem, .refl⟩).less (by omega)
    · exact (read_copied kept).trans value
  have code' := saved.code .addCoins
  have source := fun _ : Unit => text
  refine leads_branch (fun yes => ?_) fun no => ?_
  · obtain ⟨rfl, few, eq⟩ : z = n ∧ n ≤ 28 ∧ start + BitVec.ofNat 64 (40 * i) + 8#64 = data :=
      place.elim id fun other => absurd yes (by omega)
    clear place
    have narrow : ((BitVec.ofNat 64 z).setWidth 32).setWidth 64 = BitVec.ofNat 64 z := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    x_run code' 355
    refine leads_pause (known := fun fin => Changes [(r 4 - 84#64, 4)] mid fin ∧
      readLE fin (r 4 - 84#64) 4 = BitVec.ofNat 64 z ∧
      BytesAt (user p) data tx.body.outputs.val[i].scriptPubKey.code.val fin)
      ⟨by region, ?_, text⟩ ?_
    · x_fact
      rw [BitVec.ushiftRight_zero, narrow, narrow]
    rintro fin ⟨stores, size, text⟩
    have part : Part (r 4 - 84#64, 4) (r 4 - 4760#64, 4760) := by region
    refine finish (r 4 - 112#64) data _ _ fin 0 ((Since.changes stores (by
      simpa using taken_part taken part)).parts (by simpa using part)) (Nat.zero_le _)
      (changes_frozen (p := user p) stores (by simpa using by region))
      (changes_copy stores (by simpa using by region))
      (changes_copy stores (by simpa using by region)) text
      (by rw [ite_eq_left few]; exact size)
      (.inline (show Owned (reads p) (writes p) 8 (r 4 - 112#64, 32) by region) few (by region)
        mine) (by constructor <;> x_fact) (by x_fact) (by x_fact) ?_ ?_
    · x_fact
      rw [← BitVec.add_assoc]
      exact eq
    · x_fact
      rw [narrow, ← BitVec.add_assoc start, eq, BitVec.add_comm]
  · obtain ⟨rfl, ptr⟩ : z = n + 29 ∧
        readLE mid (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data :=
      place.elim (fun other => absurd other.2.1 (by omega)) id
    clear place
    have narrow : ((BitVec.ofNat 64 (n + 29)).setWidth 32).setWidth 64 =
        BitVec.ofNat 64 (n + 29) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold scriptLimit at short
      omega
    have less : (((BitVec.ofNat 64 (n + 29)).setWidth 32).setWidth 64 +
        18446744073709551587#64).setWidth 32 = (BitVec.ofNat 64 n).setWidth 32 := by
      rw [narrow, BitVec.ofNat_add, BitVec.add_assoc]
      change (BitVec.ofNat 64 n + 0#64).setWidth 32 = _
      rw [BitVec.add_zero]
    have fits : n < 2 ^ 31 := by
      unfold scriptLimit at short
      omega
    have count : ((BitVec.ofNat 64 n).setWidth 32).toNat = n := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    x_run code' 632 268
    rw [less, count]
    refine leads_branch (fun few => ?_) fun long => ?_
    · have low : ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      x_run code' 355
      refine leads_pause (known := fun fin =>
        Changes [(r 4 - 228#64, 4), (r 4 - 84#64, 4)] mid fin ∧
        readLE fin (r 4 - 84#64) 4 = BitVec.ofNat 64 n ∧
        BytesAt (user p) data tx.body.outputs.val[i].scriptPubKey.code.val fin)
        ⟨by region, ?_, text⟩ ?_
      · x_fact
        rw [BitVec.ushiftRight_zero, low, low]
      rintro fin ⟨stores, size, text⟩
      have parts : ∀ q ∈ [(r 4 - 228#64, 4), (r 4 - 84#64, 4)],
          Part q (r 4 - 4760#64, 4760) := by simpa using ⟨by region, by region⟩
      refine finish (r 4 - 112#64) data _ _ fin 0 ((Since.changes stores fun q mem =>
        taken_part taken (parts q mem)).parts fun q mem => ⟨_, .head _, parts q mem⟩)
        (Nat.zero_le _)
        (changes_frozen (p := user p) stores (by simpa using ⟨by region, by region⟩))
        (changes_copy stores (by simpa using ⟨by region, by region⟩))
        (changes_copy stores (by simpa using ⟨by region, by region⟩)) text
        (by rw [ite_eq_left few]; exact size)
        (.inline (show Owned (reads p) (writes p) 8 (r 4 - 112#64, 32) by region) few (by region)
          mine) (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact) ?_
      x_fact
      rw [low]
    · have large : n ≤ largeLimit := by
        refine le_trans ?_ (show scriptLimit ≤ largeLimit by decide)
        exact short
      have some : 0 < n := by omega
      have low : ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have flag32 : ((baseFlag tx).setWidth 32).setWidth 64 = baseFlag tx := by
        unfold baseFlag
        split <;> rfl
      x_run code' 281
      x_run code'
      refine leads_pause (known := fun out => Changes [(r 4 - 256#64, 32)] mid out ∧
        readLE out (r 4 - 256#64) 8 = 6953731#64 ∧
        readLE out (r 4 - 240#64) 8 = start + BitVec.ofNat 64 (40 * i) ∧
        readLE out (r 4 - 244#64) 4 = BitVec.ofNat 64 n ∧
        readLE out (r 4 - 232#64) 4 = baseFlag tx ∧
        readLE out (r 4 - 228#64) 4 = BitVec.ofNat 64 (n + 29))
        ⟨by region, by x_fact, by x_fact, ?_, ?_, ?_⟩ ?_
      · x_fact
        rw [BitVec.ushiftRight_zero, low, low]
      · x_fact
        rw [BitVec.ushiftRight_zero, flag32, flag32]
      · x_fact
        rw [BitVec.ushiftRight_zero, narrow, narrow]
      rintro out ⟨pushed, ret, sp8, sp4, sp16, sp20⟩
      have part : Part (r 4 - 256#64, 32) (r 4 - 4760#64, 4760) := by region
      have still₁ : Frozen (user p) mid out := changes_frozen (p := user p) pushed (by
        simpa using by region)
      have step₁ : Since H [] [(r 4 - 4760#64, 4760)] 0 mid out :=
        (Since.changes pushed (by simpa using taken_part taken part)).parts (by simpa using part)
      have enough : ∃ k, H.room out (k + units n) := by
        obtain ⟨k, all⟩ := room
        have less : units n ≤ units scriptLimit := by
          unfold units
          omega
        exact ⟨k, step₁.room _ (since.room _ (room_fewer (n := units scriptLimit - units n) (by
          rwa [show k + units n + 0 + 0 + (units scriptLimit - units n) = k + units scriptLimit by
            omega])))⟩
      have link : Canonical (readLE out (r 4 - 256#64) 8) := by
        rw [ret]
        simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
      rw [show r 4 + 18446744073709551360#64 = r 4 - 256#64 by bv_omega]
      have ⟨_, _, keep, _, _⟩ := host
      x_heap (leads_malloc (H := H) (n := n) cover) with q fin same₂ keeps grant
      rw [show r 4 + 18446744073709547264#64 = r 4 - 4352#64 by bv_omega] at grant
      have q4 : q 4 = r 4 - 248#64 := by
        rw [‹q 4 = r 4 + 18446744073709551368#64›]
        bv_omega
      have saves (j : Nat) (mem : j ∈ Wide.saved) := ‹Keeps Wide.saved q _› j mem
      have q3 : q 3 = r 6 := (saves 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
      have q5 : q 5 = BitVec.ofNat 64 i :=
        (saves 5 (by decide)).trans (by simp only [↓readPut]; try exact u5)
      have q12 : q 12 = r 7 := (saves 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
      have q13 : q 13 = baseFlag tx :=
        (saves 13 (by decide)).trans (by simp only [↓readPut]; try exact u13)
      have q14 : q 14 = BitVec.ofNat 64 height :=
        (saves 14 (by decide)).trans (by simp only [↓readPut]; try exact u14)
      have q15 : (q 15).setWidth 8 = 0#8 := by
        rw [(saves 15 (by decide)).trans (by simp only [↓readPut]; rfl)]
        exact u15
      obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
      rw [q0] at grant
      have nonzero := grant.nonzero
      have low₁ : Part (r 4 - 4352#64, 4096) (r 4 - 4760#64, 4760) := by region
      have got := (Since.grant grant).parts (T := [(r 4 - 4760#64, 4760)]) (by simpa using low₁)
      have own₁ := step₁.owned taken
      have spills : Copy out fin (r 4 - 256#64) (r 4 - 256#64) 32 :=
        (Since.grant grant).copy (taken_part own₁ part) (by simpa using by region)
      have sp8' : readLE fin (r 4 - 240#64) 8 = start + BitVec.ofNat 64 (40 * i) := by x_fact
      have sp4' : readLE fin (r 4 - 244#64) 4 = BitVec.ofNat 64 n := by x_fact
      have sp16' : readLE fin (r 4 - 232#64) 4 = baseFlag tx := by x_fact
      have sp20' : readLE fin (r 4 - 228#64) 4 = BitVec.ofNat 64 (n + 29) := by x_fact
      have still₂ : Frozen (user p) mid fin := still₁.trans same₂
      replace text : BytesAt (user p) data tx.body.outputs.val[i].scriptPubKey.code.val fin :=
        (source ()).frozen (p := user p) still₂
      have ptr' : readLE fin (start + BitVec.ofNat 64 (40 * i) + 8#64) 8 = data := by
        have := fixed_copy (p := user p) (a := start + BitVec.ofNat 64 (40 * i) + 8#64) (n := 8)
          still₂ fun x hit => rowFixed x ((show Part (start + BitVec.ofNat 64 (40 * i) + 8#64, 8)
            (start + BitVec.ofNat 64 (40 * i), 40) by region) x hit)
        x_fact
      have all : H.Owned out (r 4 - 4760#64) 4768 := step₁.owned (since.owned whole)
      have frame : Copy mid fin (r 4 - 64#64) (r 4 - 64#64) 72 := fun j lt =>
        ((Since.grant grant).copy (a := r 4 - 64#64) (n := 72) (taken_part all (by region))
          (by simpa using by region) j lt).trans
          (changes_copy pushed (by simpa using by region) j lt)
      replace saved : PutSaved p fs r m₀ fin := saved.copied host still₂ frame
      have code' := saved.code .addCoins
      x_run code' 355
      refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
      x_run code' 355
      rw [flag32, narrow, sext_word (by omega)]
      refine leads_pause (known := fun last => Changes [(r 4 - 112#64, 32)] fin last ∧
        readLE last (r 4 - 112#64) 8 = d ∧
        readLE last (r 4 - 84#64) 4 = BitVec.ofNat 64 (n + 29) ∧
        BytesAt (user p) data tx.body.outputs.val[i].scriptPubKey.code.val last)
        ⟨by region, by x_fact, ?_, ?_⟩ ?_
      · x_fact
        rw [BitVec.ushiftRight_zero, narrow]
      · rw [narrow] at text
        exact text
      rintro last ⟨stores, ptr, size, text⟩
      have part₃ : Part (r 4 - 112#64, 32) (r 4 - 4760#64, 4760) := by region
      have still₃ := changes_frozen (p := user p) stores (by simpa using by region)
      have own₃ := got.owned own₁
      have set_ := (Since.changes stores (by simpa using taken_part own₃ part₃)).parts
        (T := [(r 4 - 4760#64, 4760)]) (by simpa using part₃)
      have stay (q : Word × Nat) (mem : q ∈ [(r 4 - 4760#64, 4760)]) :
        (∃ s ∈ [(r 4 - 4760#64, 4760)], Part q s) ∨ Unused H mid q := .inl ⟨q, mem, .refl⟩
      refine finish d data _ _ last _ ((step₁.trans got (by simp) stay).trans set_ (by simp)
        stay) (by unfold units scriptLimit at *; omega) ((still₁.trans same₂).trans still₃)
        (fun j lt => (changes_copy stores (by simpa using by region) j lt).trans (frame j lt))
        (fun j lt => (changes_copy stores (by simpa using by region) j lt).trans
          (((Since.grant grant).copy (a := r 4 - 120#64) (n := 8) (taken_part all (by region))
            (by simpa using by region) j lt).trans
            (changes_copy pushed (by simpa using by region) j lt)))
        text (by rw [ite_eq_right long]; exact size)
        (.block grant (since.trans step₁ (by simp) fun q mem => .inl ⟨q, mem, .refl⟩) (by omega)
          (by region) mine set_ ptr) (by constructor <;> x_fact) (by x_fact) (by x_fact)
        (by x_fact) ?_
      x_fact
      exact BitVec.add_comm _ _

end BtcLean.Impl.ISA.X86.Chain
