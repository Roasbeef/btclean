import BtcLean.Impl.ISA.RV64.Chain.TempScript
import BtcLean.Impl.ISA.X86.Chain.CopyIndex
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Place

/-!
# The copy of a script in `AddCoins` on x86-64

Checked claims:

* `putByte`: one round of the loop that copies the script.
* `putScript`: the function has the script in its object or in the new block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells TempPlace TempScript Unused add_sub_cancel_word
  baseFlag changes_copy changes_frozen ends_apart mem_block scriptBlock scriptLimit taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u v : Nat → Word} {g : Flags} {tx : Tx} {x : TxOut} {coins : UtxoSet} {F : List (Word × Nat)}
  {i n height : Nat} {m₀ m heap : Memory} {d src : Word} {data : List UInt8}

/-- The coin in the frame has its script at `d`. The round started in the memory `m`. -/
structure PutCopied (p : Permissions) (fs : Word) (H : Heap (UserData p)) (r : Nat → Word)
    (tx : Tx) (height i : Nat) (x : TxOut) (m₀ m : Memory) (d : Word) (u : Nat → Word)
    (heap : Memory) : Prop extends PutRegs tx height i r u where
  /-- The coinbase flag for the call. -/
  u8 : u 8 = baseFlag tx
  /-- The frame. -/
  saved : PutSaved p fs r m₀ heap
  /-- What has changed in this round. -/
  since : Since H [] [(r 4 - 4760#64, 4760)] (units scriptLimit) m heap
  /-- Only writable bytes have changed. -/
  same : Frozen (user p) m heap
  /-- The amount. -/
  value : readLE heap (r 4 - 120#64) 8 = x.value.toBitVec
  /-- The script. -/
  script : TempScript (user p) H (r 4 - 112#64) x.scriptPubKey.code.val d heap
  /-- A block of the script is new. -/
  fresh : ∀ b ∈ scriptBlock d x.scriptPubKey.code.val.length, b.1 ≠ 0#64 ∧ Unused H m b

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem putByte {j : Nat} (code : Linked p CoreCoinsAMD64.image heap) (lt : j < n)
    (small : n < 2 ^ 64) (source : Shown (reads p) 1 (src + BitVec.ofNat 64 j, 1))
    (dst : Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 j, 1))
    (now : Copying 0 7 2 6 [3, 4, 5, 8, 12, 13, 14, 15] src d n v j u) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 368#64, u, g, heap, fs⟩
      (CopiedByte (Copying 0 7 2 6 [3, 4, 5, 8, 12, 13, 14, 15] src d n v) src d
        (coreAMD64AddCoinsBase + 368#64) (coreAMD64AddCoinsBase + 384#64) fs n j heap) := by
  obtain ⟨u0, u7, u2, u6, df, kept⟩ := now
  have code' := code .addCoins
  x_run code' 384 368
  refine copied_byte lt small rfl (by region)
    (by x_fact; exact clip_byte _ _) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
    exact (BitVec.ofNat_add ..).symm
  iterate 4 x_fact
  · x_keeps

set_option maxRecDepth 65536 in
/-- The copy of the script. -/
theorem putScript (host : Host p lib fs) (site : PutSite V r tx coins height F m₀)
    (lt : i < tx.body.outputs.val.length) (whole : H.Owned m (r 4 - 4760#64) 4768)
    (at_ : PutPlace p fs H r tx height i tx.body.outputs.val[i] m₀ m d src u heap) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 355#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddCoinsBase + 384#64) fs fun q out =>
        PutCopied p fs H r tx height i tx.body.outputs.val[i] m₀ m d q out) := by
  have short := site.short _ (List.getElem_mem lt)
  have stack := site.stack
  obtain ⟨⟨u4, u3, u5, u12, u13, u14, u15, df⟩, u8, u1, u2, u6, saved, since, same, value, size,
    place, source⟩ := at_
  obtain ⟨x, hx⟩ : ∃ x, tx.body.outputs.val[i] = x := ⟨_, rfl⟩
  rw [hx] at short u1 value size place source ⊢
  obtain ⟨n, length⟩ : ∃ n, x.scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  rw [length] at short u1 size place
  have limit : n < 2 ^ 31 := by
    unfold scriptLimit at short
    omega
  obtain ⟨shown, fixed⟩ := source.given.user
  rw [length] at shown fixed
  have own := place.own
  have wrap := place.wrap
  have gap : Apart (d, n) (src, n) := by
    have written : Owned (reads p) (writes p) 1 (d, n) := own
    region
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, n)] heap out)
      (spells : Spells d x.scriptPubKey.code.val out) (regs : PutRegs tx height i r q)
      (q8 : q 8 = baseFlag tx) : PutCopied p fs H r tx height i x m₀ m d q out := by
    have still := changes_frozen (p := user p) stores (by simpa using own.write)
    have mine := since.owned whole
    have away : Apart (d, n) (r 4 - 64#64, 72) := by
      rcases place.place with ⟨few, rfl⟩ | ⟨_, _, _, _, fresh⟩
      · region
      · exact (fresh.apart (a := r 4 - 4760#64) (n := 4768) whole).mono_right (by region)
    have inside {a : Word} {k : Nat} (part : Part (a, k) (r 4 - 4760#64, 4760))
        (clear : Apart (r 4 - 112#64, 28) (a, k)) : Copy heap out a a k :=
      changes_copy stores (by simpa using place.off part clear)
    have size' : readLE out (r 4 - 84#64) 4 = readLE heap (r 4 - 84#64) 4 := by
      have := inside (a := r 4 - 84#64) (k := 4) (by region) (by region)
      x_fact
    have place' := place.fill since stores
    refine ⟨regs, q8, saved.copied host still (changes_copy stores (by simpa using away)),
      since.trans (Since.changes stores (by simpa using place.used since)) (by simp) ?_,
      same.trans still, ?_, ?_, ?_⟩
    · simpa using place.part
    · have := inside (a := r 4 - 120#64) (k := 8) (by region) (by region)
      x_fact
    · refine (show TempPlace (user p) H (r 4 - 4760#64, 4760) m (r 4 - 112#64)
        x.scriptPubKey.code.val.length d out by rwa [length]).script ?_ spells
      rw [length, show r 4 - 112#64 + 28#64 = r 4 - 84#64 by bv_omega]
      exact size'.trans size
    · intro b mem
      rw [length] at mem
      obtain ⟨long, rfl⟩ := mem_block.mp mem
      rcases place.place with ⟨few, -⟩ | ⟨-, nonzero, -, -, new⟩
      · omega
      · exact ⟨nonzero, new⟩
  have code' := saved.code .addCoins
  x_run code' 384 368
  by_cases empty : x.scriptPubKey.code.val = []
  · have zero : n = 0 := by rw [← length, empty]; rfl
    subst zero
    refine leads_branch (fun _ => ?_) fun no => absurd (by simp) no
    exact reached (finish _ _ .refl (by rw [empty]; exact fun j lt => absurd lt (Nat.not_lt_zero j))
      (by constructor <;> x_fact) (by x_fact))
  have pos : 0 < x.scriptPubKey.code.val.length := List.length_pos_iff.mpr empty
  have some : 0 < n := by rwa [length] at pos
  refine leads_branch (fun yes => absurd yes.symm (ends_apart some (by omega))) fun _ => ?_
  refine from_there (leads_moveLoop (kept := [3, 4, 5, 8, 12, 13, 14, 15]) (v := u)
    (done := coreAMD64AddCoinsBase + 384#64) (j := 0) (k := 7) (s := 2) (t := 6) pos
    (fun j q g mem lt same from_ to_ now => putByte (saved.code.frozen same) lt
      (by omega) from_ to_ now) (by rwa [length]) source.same
    (by rwa [length]) (by rwa [length]) (by rw [length]; omega)
    ⟨by x_fact, by rw [length]; x_fact; exact add_sub_cancel_word _ _, by x_fact, by x_fact,
      by x_fact, by x_keeps⟩) ?_
  rintro w g out ⟨stores, spells, now⟩
  obtain ⟨w0, w7, w2, w6, df', kept⟩ := now
  rw [length] at stores
  exact reached (finish _ _ stores spells (by constructor <;> x_fact) (by x_fact))

end BtcLean.Impl.ISA.X86.Chain
