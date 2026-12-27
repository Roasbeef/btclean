import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Tallying
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.TransactionLength

/-!
  # The sizes of the transactions in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `tallyLoop`: each of the two loops adds the sizes of all transactions to its counter.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Rows Since TxAt TxRefAt changes_copy keeps_after
  more_rows next_room next_rows taken_part wantedSize)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a w last : Word}
  {m heap mid : Memory} {r u : Nat → Word} {g : Flags} {c : Nat} {allow : Bool}
  {S : List (Word × Nat)}

/-- The function changes a part of its stack. -/
theorem Closing.store (now : Closing p H fs c r m u heap)
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 4 - 17544#64, 17544)) :
    Since H [] (ranges r) c m mid ∧ FreshState (user p) H (r 6) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (now.step.owned stackTaken) ((inside q mem).trans (.head (by decide)))
  exact ⟨now.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    now.fresh.since step fun q mem =>
      stateGap.mono ((inside q mem).trans (.head (by decide)))⟩

set_option hygiene false in
/-- One of the two loops. The arguments are the flag, the start and the end of the loop, the return
address, and the distances of the stream, of the slot with its pointer and of the counter. -/
local macro "tally_with " flag:term:max h:num e:num head:term:max ret:term:max stream:term:max
    slot:term:max counter:term:max lowStream:term:max lowCounter:term:max : tactic => `(tactic|
  (simp only [tallyStream] at stream target
   simp only [tallyCounter] at total target
   change Leads p lib ⟨coreAMD64ContextualCheckBlockBase + $head, u, g, heap, fs⟩ _
   replace target : readLE heap (r 4 - $slot) 8 = r 4 - $counter := by
     rw [← target]
     congr 1
     bv_omega
   x_run code'
   refine leads_pause (known := fun mid => Changes [(r 4 - 816#64, 8)] heap mid ∧
     InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 816#64) 8 = $ret ∧
     readLE mid (r 4 - $counter) 8 = w ∧ readLE mid (r 4 - $slot) 8 = r 4 - $counter ∧
     TxAt (user p) d tx mid ∧ Later (user p) heap mid)
     ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by assumption,
       by assumption⟩ ?_
   · constructor <;> x_fact
   clear code' code back s15 s14 s13 s12 s5 s3 sg later target total tx_ old saved
   rintro mid ⟨stores, saved, later, ret, total, target, tx_, old⟩
   obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
   have early (out : Memory) (more : Changes [(r 4 - 952#64, 144), (r 4 - $counter, 8)] mid out) :
       Changes [(r 4 - 952#64, 144), (r 4 - $counter, 8)] heap out := .trans (by region) more
   clear stores
   have low : r 4 + $lowStream = r 4 - $stream := by bv_omega
   have target' : readLE mid (r 4 - $stream + 8#64) 8 = r 4 - $counter := by x_fact
   rw [low]
   have place (q : Nat → Word) (q4 : q 4 = r 4 - 816#64) (q6 : q 6 = r 4 - $stream)
       (df : Forward q) : TxLength.Site p (r 4 - $counter) q mid := by
     refine ⟨?_, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [q4, q6]
     case refine_1 => rw [ret, Wide.Canonical]; decide
     case refine_5 => exact target'
     all_goals region
   x_call (leads_transactionLength (counter := r 4 - $counter) (allow := $flag) (tx := tx) host code
     (place _ (by x_fact) (by x_fact) (by x_fact)) tx_ (by simp only [↓readPut]; rfl))
     with q out changes added
   rw [show r 4 + $lowCounter = r 4 - $counter by bv_omega, total] at added
   have all : Changes [(r 4 - 952#64, 144), (r 4 - $counter, 8)] heap out :=
     early out (by region)
   have step := store _ out all (by simpa using ⟨by region, by region⟩)
   have copy : Copy heap out (r 4 - 800#64) (r 4 - 800#64) 24 :=
     changes_copy all (by simpa using ⟨by region, by region⟩)
   clear all early store
   have code' := code .contextualCheckBlock
   x_run code' $h $e
   refine .done ⟨by dsimp only; split <;> rfl, rfl, ⟨⟨?_, by x_fact, by x_fact, by x_fact,
     by assumption, step.1, step.2⟩, ?_, ?_⟩, by x_fact, ?_, old, copy, added⟩
   · constructor <;> x_fact
   · change _ = r 4 - $stream
     x_fact
   · change readLE out (r 4 - $stream + 8#64) 8 = r 4 - $counter
     x_fact
   · dsimp only
     x_keeps))

set_option maxRecDepth 65536 in
/-- The size of one transaction. -/
theorem tallyStep {tx : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72))
    (now : Tallying allow p H fs c r m u heap) (ref : TxRefAt (user p) a tx heap) (u3 : u 3 = a)
    (end_ : u 12 = last) (total : readLE heap (tallyCounter r allow) 8 = w) :
    Leads p lib ⟨tallyHead allow, u, g, heap, fs⟩ (Reached (if last = a + 16#64 then tallyExit allow
      else tallyHead allow) fs fun u' heap' =>
        Tallying allow p H fs c r m u' heap' ∧ u' 3 = a + 16#64 ∧ Keeps tallyKept u' u ∧
        Frozen (user p) heap heap' ∧ Copy heap heap' (r 4 - 800#64) (r 4 - 800#64) 24 ∧
        readLE heap' (tallyCounter r allow) 8 = w + BitVec.ofNat 64 (wantedSize allow tx)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    stackTaken stateGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨saved, u4, u5, df, later, step, fresh⟩, stream, target⟩ := now
  obtain ⟨⟨shown, fixed⟩, d, ptr, tx_⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  cases allow
  · tally_with false 808 830 808#64 4319113#64 680#64 672#64 712#64 18446744073709550936#64
      18446744073709550904#64
  · tally_with true 896 921 896#64 4319204#64 696#64 688#64 704#64 18446744073709550920#64
      18446744073709550912#64

/-- The sizes of all transactions. -/
theorem tallyLoop {xs : List Tx} {tx : Tx} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72))
    (now : Tallying allow p H fs c r m u heap)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (u3 : u 3 = a) (end_ : u 12 = last)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (total : readLE heap (tallyCounter r allow) 8 = w) :
    Leads p lib ⟨tallyHead allow, u, g, heap, fs⟩ (Reached (tallyExit allow) fs fun u' heap' =>
      Tallying allow p H fs c r m u' heap' ∧ Keeps tallyKept u' u ∧ Frozen (user p) heap heap' ∧
      Copy heap heap' (r 4 - 800#64) (r 4 - 800#64) 24 ∧ readLE heap' (tallyCounter r allow) 8 =
        w + BitVec.ofNat 64 ((tx :: xs).map (wantedSize allow)).sum) := by
  induction xs generalizing tx a w u g heap with
  | nil =>
    refine (tallyStep host stack stackTaken stateGap now rows.1 u3 end_ total).mono ?_
    rintro ⟨_, q, f, out, seg⟩ ⟨pc, tls, now, _, keeps, old, copy, total⟩
    rw [ite_eq_left (show last = a + 16#64 from behind)] at pc
    exact ⟨pc, tls, now, keeps, old, copy, by simpa using total⟩
  | cons y xs ih =>
    refine from_there (tallyStep host stack stackTaken stateGap now rows.1 u3 end_ total)
      fun q f out ⟨now', next, keeps, old, copy, total⟩ => ?_
    rw [ite_eq_right fun eq => more_rows (by decide) room (behind.symm.trans eq)]
    rw [List.map_cons, List.sum_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine (ih now' (rows.2.frozen old) (next_room room) next ?_ ?_ total).mono ?_
    · rw [keeps 12 (by simp), end_]
    · rw [behind, BitVec.add_assoc]
      exact next_rows
    · rintro ⟨_, q', f', out', seg⟩ ⟨pc, tls, now, more, old', copy', total⟩
      exact ⟨pc, tls, now, keeps_after more keeps, old.trans old',
        fun i lt => (copy' i lt).trans (copy i lt), total⟩

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
