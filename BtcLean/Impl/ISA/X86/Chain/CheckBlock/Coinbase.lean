import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Others

/-!
  # The coinbase of a block in CheckBlock of Core on x86-64

  Checked claims:
  * `coinbase`: the function goes on if exactly the first transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Later TxRefAt Rows TxAt)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {c : Nat} {g : Flags}
  {post : State → Prop}

/-- The registers of `Summing` outside the memory. -/
theorem Summing.keep {n : Nat} {w : Nat → Word} (now : Summing p H fs c n r m u heap)
    (keeps : Keeps [3, 4, 5, 12, 13, 14, 15, 48] w u) : Summing p H fs c n r m w heap := by
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, ⟨u12, u13⟩, ⟨u15, first, count, size⟩, u3,
    u14, object, stream, again⟩ := now
  exact ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step, fresh⟩,
    ⟨(congrArg _ (by x_fact)).trans u12, (congrArg _ (by x_fact)).trans u13⟩,
    ⟨by x_fact, first, count, size⟩, by x_fact, by x_fact, object, stream, again⟩

set_option maxRecDepth 65536 in
/-- The coinbase test of the first transaction. -/
theorem firstTest {tx : Tx} {xs : List Tx} (site : Site p H params b r m) (host : Host p lib fs)
    (now : Summing p H fs c b.txs.val.length r m u heap) (cons : b.txs.val = tx :: xs) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 493#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 506#64) fs fun q out =>
        Summing p H fs c b.txs.val.length r m q out ∧
          q 0 = if tx.Coinbase then 1#64 else 0#64) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨_, start, first', last, room, rows⟩ := site.txs
  change readLE m (r 7 + 80#64) 8 = start at first'
  rw [cons] at rows
  generalize b.txs.val.length = n at *
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, ⟨u15, first, count, size⟩, u3, u14,
    object, stream, again⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  replace rows := rows.frozen later
  obtain ⟨⟨shown, fixed⟩, d, ptr, tx_⟩ := rows.1
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have first'' := first.trans first'
  have code' := code .checkBlock
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 352#64, 8)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 352#64) 8 = 4289338#64 ∧
    readLE mid (r 4 - 336#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE mid (r 4 - 328#64) 8 = r 4 - 280#64 ∧
    readLE mid (r 4 - 320#64) 8 = BitVec.ofNat 64 n ∧
    readLE mid (r 4 - 312#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE mid (r 4 - 304#64) 8 = BitVec.ofNat 64 (16 * n) ∧
    readLE mid (r 4 - 272#64) 8 = r 4 - 288#64 ∧ TxAt (user p) d tx mid)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later first first' first'' count size object
    stream again tx_
  rintro mid ⟨stores, saved, later, ret, first, object, count, again, size, stream, tx_⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 376#64, 32)] mid out) :
      Changes [(r 4 - 376#64, 32)] heap out := .trans (by region) more
  clear stores
  refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = d ∧ Wish r w ∧ w 3 = r 7 ∧
    w 5 = r 6 ∧ w 14 = 0#64 ∧ w 15 = readLE m (r 7 + 88#64) 8 ∧ Forward w) ⟨by x_fact, by x_fact,
    ?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> simp only [↓readPut, wish.u12, wish.u13]
  rintro w ⟨w4, w7, wish, w3, w5, w14, w15, df⟩
  have link : Canonical (readLE mid (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  x_call (leads_isCoinBase (tx := tx) host code link df (by rw [w4]; region) (by rw [w4]; region)
    (by rw [w7]; exact tx_)) with q out changes q0
  rw [show w 4 + 18446744073709551592#64 = r 4 - 376#64 by rw [w4]; bv_omega] at changes
  have step := store _ out (early out (by region)) (by simpa using by region)
  refine reached ⟨⟨⟨?_, ⟨by x_fact, by x_fact, by x_fact⟩, by assumption, step.1, step.2⟩, ?_,
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩, q0⟩
  · constructor <;> x_fact
  · constructor
    · exact (congrArg _ (by x_fact)).trans wish.u12
    · exact (congrArg _ (by x_fact)).trans wish.u13

set_option maxRecDepth 65536 in
/-- The test of the coinbase. -/
theorem coinbase (site : Site p H params b r m) (host : Host p lib fs)
    (now : Summing p H fs c b.txs.val.length r m u heap) (fits : b.LengthWithinLimits)
    (missing : ∀ u g heap, Stage p H fs c r m u heap → ¬b.FirstIsCoinbase →
      Leads p lib ⟨faultBase .missing, u, g, heap, fs⟩ post)
    (multiple : ∀ u g heap, Stage p H fs c r m u heap → ¬b.NoLaterCoinbase →
      Leads p lib ⟨faultBase .multiple, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Summing p H fs c b.txs.val.length r m u heap → b.FirstIsCoinbase →
      b.NoLaterCoinbase → Leads p lib ⟨coreAMD64CheckBlockBase + 970#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 493#64, u, g, heap, fs⟩ post := by
  obtain ⟨some, fits, _⟩ := fits
  simp only [witnessScaleFactor, maxBlockWeight] at fits
  obtain ⟨tx, xs, cons⟩ := List.exists_cons_of_ne_nil some
  refine from_there (firstTest site host now cons) fun q g out ⟨now, q0⟩ => ?_
  have stack := site.stack
  obtain ⟨_, start, first', last, room, rows⟩ := site.txs
  change readLE m (r 7 + 80#64) 8 = start at first'
  replace rows := rows.frozen now.later
  have isFirst : b.FirstIsCoinbase ↔ tx.Coinbase := by
    unfold Block.FirstIsCoinbase
    rw [cons]
  have isLater : b.NoLaterCoinbase ↔ ∀ y ∈ xs, ¬y.Coinbase := by
    unfold Block.NoLaterCoinbase
    rw [cons]
    simp
  have long : b.txs.val.length = xs.length + 1 := congrArg List.length cons
  rw [isFirst] at missing next
  rw [isLater] at multiple next
  rw [cons] at rows room
  have code := now.saved.code
  have u4 := now.regs.u4
  have size := now.size
  have count := now.count
  have first := now.first.trans first'
  have code' := code .checkBlock
  by_cases one : tx.Coinbase
  · rw [ite_eq_left one] at q0
    x_run code' 514 872
    x_run code' 564
    rw [toNat_small (by omega)]
    refine leads_branch (fun more => ?_) fun none => ?_
    · cases xs with
      | nil =>
        rw [long] at more
        exact absurd more (Nat.lt_irrefl 16)
      | cons y ys =>
        refine (others (i := 1) (r := r) (start := start) (n := b.txs.val.length) code stack
          first count rows.2 (by rw [long, List.length_cons]; omega) (by omega) rfl (by x_fact)
          (by x_fact) (by x_fact)).bind ?_
        rintro ⟨_, w, _, _, _⟩ ⟨same, tls, keeps, h⟩
        dsimp only at same tls keeps h
        subst same tls
        have now := now.keep (w := w) (by clear q0 u4; x_keeps)
        rcases h with ⟨rfl, all⟩ | ⟨rfl, no⟩
        · exact next _ _ _ now one all
        · exact multiple _ _ _ now.toStage no
    · obtain rfl : xs = [] := by
        rw [long] at none
        exact List.eq_nil_of_length_eq_zero (by omega)
      x_run code' 970
      exact next _ _ _ (now.keep (by clear q0 u4; x_keeps)) one (by simp)
  · rw [ite_eq_right one] at q0
    x_run code' 514 872
    exact missing _ _ out now.toStage one

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
