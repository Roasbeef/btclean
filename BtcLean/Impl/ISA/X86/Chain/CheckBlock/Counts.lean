import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Counts
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Adding
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Size

/-!
  # The signature operations in CheckBlock of Core on x86-64

  The sum has 32 bits. The size limit keeps it far below this bound.

  Checked claims:
  * `counts`: the function goes on if the number of operations is within the limit.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Later Rows TxAt TxRefAt fixed_copy more_rows next_room
  next_rows some_rows)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault legacy_sum)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs a : Word} {params : PowParams} {b : BtcLean.Block} {c n : Nat} {g : Flags}
  {tx : Tx} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The count of one transaction. -/
theorem added {last : Word} (site : Site p H params b r m) (host : Host p lib fs)
    (now : Adding p H fs c r m a last n u heap) (ref : TxRefAt (user p) a tx heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1408#64, u, g, heap, fs⟩ (Reached
      (if last = a + 16#64 then coreAMD64CheckBlockBase + 1430#64
        else coreAMD64CheckBlockBase + 1408#64) fs fun u' heap' =>
          Frozen (user p) heap heap' ∧
            Adding p H fs c r m (a + 16#64) last (n + tx.legacySigOpCount) u' heap') := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  clear site
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, u3, u15, u14, end_, state⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have code' := code .checkBlock
  have old : Later (user p) heap heap := .refl
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 352#64, 8)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ Later (user p) heap mid ∧
    readLE mid (r 4 - 352#64) 8 = 4290252#64 ∧ readLE mid (r 4 - 336#64) 8 = last ∧
    readLE mid (r 4 - 344#64) 8 = r 4 - 136#64 ∧ TxAt (user p) d tx mid)
    ⟨by region, ?_, by assumption, by assumption, by x_fact, by x_fact, by x_fact,
      by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later old end_ state object
  rintro mid ⟨stores, saved, later, old, ret, end_, state, object⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 584#64, 240)] mid out) :
      Changes [(r 4 - 584#64, 240)] heap out := .trans (by region) more
  clear stores
  have link (q : Nat → Word) (q4 : q 4 = r 4 - 352#64) : Canonical (readLE mid (q 4) 8) := by
    rw [q4, ret, Wide.Canonical]
    decide
  refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = d ∧ Wish r w ∧ w 3 = r 7 ∧
    w 5 = r 6 ∧ w 14 = zx (word n) ∧ w 15 = a + 16#64 ∧ Forward w) ⟨by x_fact, by x_fact,
    ?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> simp only [↓readPut, wish.u12, wish.u13]
  clear wish
  rintro w ⟨w4, w7, wish, w3, w5, w14, w15, df⟩
  x_call (leads_legacySigOpCount (tx := tx) host code (link w w4) df (by rw [w4]; region)
    (by rw [w4]; region) (by rw [w7]; exact object)) with q out changes q0
  rw [show w 4 + 18446744073709551384#64 = r 4 - 584#64 by rw [w4]; bv_omega] at changes
  have step := store _ out (early out (by region)) (by simpa using by region)
  clear early store
  have code' := code .checkBlock
  x_run code' 1408 1430
  rw [zx_sum]
  refine .done ⟨by dsimp only; split <;> rfl, rfl, by assumption, ⟨⟨?_, ⟨by x_fact, by x_fact,
    by x_fact⟩, by assumption, step.1, step.2⟩, ?_, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩⟩
  · constructor <;> x_fact
  · constructor
    · exact (congrArg _ (by x_fact)).trans wish.u12
    · exact (congrArg _ (by x_fact)).trans wish.u13

/-- The loop over the counts. -/
theorem addedAll {xs : List Tx} {last : Word} (site : Site p H params b r m) (host : Host p lib fs)
    (now : Adding p H fs c r m a last n u heap)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (space : a.toNat + 16 * (tx :: xs).length < 2 ^ 63)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1408#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 1430#64) fs fun u' heap' =>
        Adding p H fs c r m last last (n + ((tx :: xs).map Tx.legacySigOpCount).sum) u'
          heap') := by
  induction xs generalizing tx a n u g heap with
  | nil =>
    refine from_there (added site host now rows.1) fun q g out ⟨_, now⟩ => ?_
    have next : last = a + 16#64 := behind
    rw [ite_eq_left next]
    rw [← next] at now
    exact reached (by simpa using now)
  | cons y xs ih =>
    refine from_there (added site host now rows.1) fun q g out ⟨old, now⟩ => ?_
    rw [ite_eq_right fun eq => more_rows (by decide) space (behind.symm.trans eq)]
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine ih now (rows.2.frozen old) (next_room space) (behind.trans ?_)
    rw [BitVec.add_assoc]
    exact next_rows

/-- The product with 32 bits. -/
theorem four_times {k : Nat} (small : k * 4 < 2 ^ 32) :
    ((word k).setWidth 32 <<< 2).toNat = k * 4 := by
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The test of the signature operations. -/
theorem counts (site : Site p H params b r m) (host : Host p lib fs)
    (stage : Stage p H fs c r m u heap) (wish : Wish r u) (u3 : u 3 = r 7)
    (state : readLE heap (r 4 - 344#64) 8 = r 4 - 136#64) (fits : b.LengthWithinLimits)
    (large : ∀ u g heap, Stage p H fs c r m u heap →
      readLE heap (r 4 - 344#64) 8 = r 4 - 136#64 →
      ¬LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val →
      Leads p lib ⟨faultBase .counts, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Stage p H fs c r m u heap → Wish r u → u 3 = r 7 →
      LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1443#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1382#64, u, g, heap, fs⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨some, fits, size⟩ := fits
  simp only [witnessScaleFactor, maxBlockWeight] at fits size
  have bound := legacy_sum (b := b) (by omega)
  obtain ⟨⟨shown, fixed⟩, start, first, last, space, rows⟩ := site.txs
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  simp only [BitVec.add_assoc, addLiterals] at last
  unfold LegacySigOpCountWithinLimit at large next
  generalize b.txs.val = xs at *
  obtain ⟨tx, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩ := stage
  have ⟨want, want'⟩ := wish
  have both := fixed_copy (p := user p) later fixed
  have first' : readLE heap (r 7 + 80#64) 8 = start := by x_fact
  have last' : readLE heap (r 7 + 88#64) 8 =
      start + BitVec.ofNat 64 (16 * (tx :: xs).length) := by x_fact
  replace rows := rows.frozen later
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkBlock
  x_run code' 1408 1443
  refine leads_branch (fun yes => absurd yes (some_rows (by decide) space)) fun _ => ?_
  x_run code' 1408
  refine leads_pause (known := fun fin => Changes [(r 4 - 336#64, 8)] heap fin ∧
    InsertSaved p fs r m fin ∧ Later (user p) m fin ∧
    Rows (user p) (TxRefAt (user p)) 16 start (tx :: xs) fin ∧
    readLE fin (r 4 - 344#64) 8 = r 4 - 136#64 ∧
    readLE fin (r 4 - 336#64) 8 = start + BitVec.ofNat 64 (16 * (tx :: xs).length))
    ⟨by region, ?_, by assumption, by assumption, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, later, rows, state, end_⟩
  have step := store _ fin stores (by simpa using by region)
  refine from_there (addedAll (c := c) (a := start) (n := 0) site host ⟨⟨saved, ⟨by x_fact,
    by x_fact, by x_fact⟩, later, step.1, step.2⟩, ?_, by x_fact, by x_fact, by x_fact; rfl, end_,
    state⟩ rows space rfl) ?_
  · constructor <;> simp only [↓readPut, want, want']
  clear * - stack large next bound size
  intro w g out now
  rw [Nat.zero_add] at now
  generalize ((tx :: xs).map Tx.legacySigOpCount).sum = k at *
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, ⟨want, want'⟩, u3, u15, u14, end_, state⟩ :=
    now
  have code' := saved.code .checkBlock
  x_run code' 1443 1470
  rw [four_times (by omega)]
  refine leads_branch (fun more => ?_) fun fits => ?_
  · exact large _ _ out ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step, fresh⟩ state
      (Nat.not_le_of_lt more)
  · refine next _ _ out ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step, fresh⟩ ?_
      (by x_fact) (Nat.le_of_not_lt fits)
    constructor <;> simp only [↓readPut, want, want']

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
