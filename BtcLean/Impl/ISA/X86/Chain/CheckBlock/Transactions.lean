import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.NewState
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Walking
import BtcLean.Impl.ISA.X86.Chain.CheckTransaction

/-!
  # The loop over the transactions in CheckBlock of Core on x86-64

  The function builds a new state on its stack for each transaction and calls
  `CheckTransaction`.

  Checked claims:
  * `transactions`: the function goes on if every transaction passes `CheckTransaction`.
    Else it comes to the reject path with a rejected state on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later RejectedState Rows ShortState Since StringAt TxAt
  TxRefAt below fixed_copy more_rows next_room next_rows room_fewer taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (txCost tx_small)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs a : Word} {params : PowParams} {b : BtcLean.Block} {c : Nat} {g : Flags}
  {tx : Tx} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The new state. -/
theorem stateBuilt (site : Site p H params b r m) (host : Host p lib fs)
    (now : Walking p H fs c r m a u heap) (ref : TxRefAt (user p) a tx heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1068#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 1163#64) fs fun u heap' =>
        Walking p H fs c r m a u heap' ∧ NewState p H r heap' ∧ u 6 = r 4 - 136#64 ∧
          TxAt (user p) (u 7) tx heap' ∧ Later (user p) heap heap') := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stack := site.stack
  have stackTaken := site.stackTaken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, u3, u15, u14, state, reason, message,
    next⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have old : Later (user p) heap heap := .refl
  have code' := code .checkBlock
  x_run code' 1163
  refine leads_pause (known := fun fin => Changes [(r 4 - 328#64, 264)] heap fin ∧
    InsertSaved p fs r m fin ∧ Later (user p) m fin ∧ TxAt (user p) d tx fin ∧
    Later (user p) heap fin ∧ readLE fin (r 4 - 344#64) 8 = r 4 - 136#64 ∧
    readLE fin (r 4 - 336#64) 8 = r 4 - 112#64 ∧ readLE fin (r 4 - 320#64) 8 = r 4 - 80#64 ∧
    readLE fin (r 4 - 312#64) 8 = a ∧
    readLE fin (r 4 - 136#64) 4 = 0#64 ∧ readLE fin (r 4 - 128#64) 8 = r 4 - 112#64 ∧
    readLE fin (r 4 - 120#64) 8 = 0#64 ∧ readLE fin (r 4 - 96#64) 8 = r 4 - 80#64 ∧
    readLE fin (r 4 - 88#64) 8 = 0#64)
    ⟨by region, ?_, by assumption, by assumption, by assumption, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact; rfl, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, later, object, old, state, reason, message, next, mode, ptr1, size1,
    ptr2, size2⟩
  have step := store _ fin stores (by simpa using by region)
  have taken := step.1.owned stackTaken
  refine reached ⟨⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step.1, step.2⟩, ?_,
    by x_fact, by x_fact, by x_fact, state, reason, message, next⟩, ⟨?_, ?_, ?_⟩, by x_fact, ?_,
    old⟩
  · constructor <;> simp only [↓readPut, wish.u12, wish.u13]
  · refine ⟨?_, taken_part taken (by region), mode, ?_, ?_⟩
    · change Owned (reads p) (writes p) _ _
      region
    · x_fact
    · x_fact
  · refine ⟨by x_fact, r 4 - 112#64, by x_fact, .inl ⟨rfl, by decide, by bv_omega⟩⟩
  · refine ⟨by x_fact, r 4 - 80#64, by x_fact, .inl ⟨rfl, by decide, by bv_omega⟩⟩
  · simp only [↓readPut]
    exact object

/-- A transaction has failed. The state on the stack has the rejection. -/
structure Failed (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (tx : Tx) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p H fs c r m u heap where
  /-- The pointer to the transaction. -/
  next : ∃ a, readLE heap (r 4 - 312#64) 8 = a ∧ TxRefAt (user p) a tx heap
  /-- The rejection. -/
  rejected : RejectedState (user p) H (r 4 - 136#64) 1#64 m heap
  /-- Its strings are short. -/
  short : ShortState (r 4 - 136#64) heap

set_option maxRecDepth 65536 in
/-- The call of `CheckTransaction`. -/
theorem called (site : Site p H params b r m) (host : Host p lib fs) (cover : SetCover p lib H)
    (now : Walking p H fs c r m a u heap) (new : NewState p H r heap) (u6 : u 6 = r 4 - 136#64)
    (object : TxAt (user p) (u 7) tx heap) (ref : TxRefAt (user p) a tx heap)
    (small : tx.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + (tx.body.inputs.val.length + 3))))
    (failed : ¬tx.CheckTransaction → ∀ u g heap,
      Failed p H fs (c + (tx.body.inputs.val.length + 3)) r m tx u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩ post)
    (next : tx.CheckTransaction → ∀ u g heap', Later (user p) heap heap' →
      Walking p H fs (c + (tx.body.inputs.val.length + 3)) r m a u heap' →
      NewState p H r heap' →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1024#64, u, g, heap', fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1163#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stateGap := site.stateGap
  have stackTaken := now.step.owned site.stackTaken
  have texts := site.txTexts.frozen now.later
  have repeated := site.repeated.frozen now.later
  have room := now.step.left room
  have first := now.step
  have fresh := now.fresh
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  clear site
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, _, _⟩, wish, u3, u15, u14, state, reason, message,
    cursor⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  obtain ⟨d, u7⟩ : ∃ d, u 7 = d := ⟨_, rfl⟩
  rw [u7] at object
  have old : Later (user p) heap heap := .refl
  have code' := code .checkBlock
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 352#64, 8)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 352#64) 8 = 4290000#64 ∧
    readLE mid (r 4 - 344#64) 8 = r 4 - 136#64 ∧ readLE mid (r 4 - 336#64) 8 = r 4 - 112#64 ∧
    readLE mid (r 4 - 320#64) 8 = r 4 - 80#64 ∧ readLE mid (r 4 - 312#64) 8 = a ∧
    TxAt (user p) d tx mid ∧ TxRefAt (user p) a tx mid ∧ Later (user p) heap mid ∧
    Constant p coreAMD64TransactionTextsBase coreAMD64TransactionTexts mid ∧
    Constant p coreAMD64RepeatedTextBase coreAMD64RepeatedText mid)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by assumption, by assumption, by assumption, by assumption, by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later state reason message cursor object ref old
    texts repeated
  rintro mid ⟨stores, saved, later, ret, state, reason, message, cursor, object, ref, old, texts,
    repeated⟩
  have pushed : Since H [] [(r 4 - 352#64, 8)] 0 heap mid := .changes stores (by
    simpa using taken_part stackTaken (by region))
  replace new : NewState p H r mid := ⟨new.fresh.since pushed (by simpa using by region),
    new.reason.since pushed (taken_part stackTaken (by region)) (by simpa using by region),
    new.message.since pushed (taken_part stackTaken (by region)) (by simpa using by region)⟩
  replace fresh := fresh.since pushed (by simpa using stateGap.mono (by region))
  replace room := pushed.left (d := tx.body.inputs.val.length + 3) (by simpa using room)
  replace first : Since H [] (ranges r) c m mid := first.trans (d := 0) pushed (by simp)
    (by simpa using .inl (.inr (by region)))
  replace stackTaken := pushed.owned stackTaken
  clear pushed stores
  refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = d ∧ w 6 = r 4 - 136#64 ∧
    Wish r w ∧ w 3 = r 7 ∧ w 5 = r 6 ∧ w 14 = r 4 - 96#64 ∧ w 15 = readLE m (r 7 + 88#64) 8 ∧
    Forward w) ⟨by x_fact, by x_fact, by x_fact, ?_, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩ ?_
  · constructor <;> simp only [↓readPut, wish.u12, wish.u13]
  clear wish
  rintro w ⟨w4, w7, w6, wish, w3, w5, w14, w15, df⟩
  have place : TxSite p H tx w mid := by
    refine ⟨?_, df, ?_, ?_, ?_, ?_, ?_, ?_, texts, repeated, small⟩ <;> simp only [w4, w7, w6]
    · rw [ret, Wide.Canonical]
      decide
    · region
    · region
    · exact taken_part stackTaken (by region)
    · exact object
    · exact new.fresh
    · region
  x_heap (leads_checkTransaction host saved.code cover place room) with q out same keeps
    ⟨judged, short⟩
  rw [w6, show w 4 + 18446744073709546792#64 = r 4 - 5176#64 by rw [w4]; bv_omega] at judged
  rw [w6] at short
  have low := taken_part stackTaken (show Part (r 4 - 344#64, 40) _ by region)
  have frame := taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region)
  have mine := taken_part stackTaken (show Part (r 4 - 136#64, 72) _ by region)
  have total (S : List (Word × Nat)) (step : Since H [] S (tx.body.inputs.val.length + 3) mid out)
      (inside : ∀ q ∈ S, Part q (r 4 - 16744#64, 16744)) :
      Since H [] (ranges r) (c + (tx.body.inputs.val.length + 3)) m out ∧
        FreshState (user p) H (r 6) out :=
    ⟨first.trans step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
      fresh.since step fun q mem => stateGap.mono ((inside q mem).trans (.head (by decide)))⟩
  have wish : Wish r q := ⟨(congrArg _ (by x_fact)).trans wish.u12,
    (congrArg _ (by x_fact)).trans wish.u13⟩
  rcases judged with ⟨ok, q0, step⟩ | ⟨bad, q0, step, rejected⟩
  · have both := total _ step (by simpa using by region)
    have copy := step.copy low (by simpa using by region)
    replace saved := saved.copied host same (step.copy frame (by simpa using by region))
    have later : Later (user p) m out := by assumption
    have old : Later (user p) heap out := by assumption
    replace state : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
    replace reason : readLE out (r 4 - 336#64) 8 = r 4 - 112#64 := by x_fact
    replace message : readLE out (r 4 - 320#64) 8 = r 4 - 80#64 := by x_fact
    replace cursor : readLE out (r 4 - 312#64) 8 = a := by x_fact
    have code' := saved.code .checkBlock
    x_run code' 1024 1176
    refine leads_branch (fun zero => absurd (q0.symm.trans zero) (by decide)) fun _ => ?_
    exact next ok _ _ out old ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, both.1,
      both.2⟩, wish, by x_fact, by x_fact, by x_fact, state, reason, message, cursor⟩
      ⟨new.fresh.since step (by simpa using by region),
        new.reason.since step (taken_part mine (by region)) (by simpa using by region),
        new.message.since step (taken_part mine (by region)) (by simpa using by region)⟩
  · have both := total _ step (by simpa using ⟨by region, by region⟩)
    have copy := step.copy low (by simpa using ⟨by region, by region⟩)
    replace saved := saved.copied host same
      (step.copy frame (by simpa using ⟨by region, by region⟩))
    have later : Later (user p) m out := by assumption
    replace cursor : readLE out (r 4 - 312#64) 8 = a := by x_fact
    have code' := saved.code .checkBlock
    x_run code' 1024 1176
    refine leads_branch (fun _ => ?_) fun some => absurd q0 some
    exact failed bad _ _ out ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, both.1, both.2⟩,
      ⟨a, cursor, ref⟩, rejected.before first, short q0⟩

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551272#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by region

/-- The return of an empty string. The call stores the return address below `sp`. -/
theorem leads_dropEmpty {old mid : Memory} {w : Nat → Word} {f : Flags} {sp d : Word}
    (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image mid)
    (heaps : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE mid (w 4) 8))
    (df : Forward w) (w4 : w 4 = sp - 8#64) (push : Changes [(sp - 8#64, 8)] old mid)
    (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272))
    (taken : H.Owned old (sp - 4272#64) 4272) (own : Owned (reads p) (writes p) 8 (d, 32))
    (ownTaken : H.Owned old d 32) (gap : Apart (below sp) (d, 32))
    (text : StringAt (user p) H d 0 [] old) (w7 : w 7 = d) :
    Leads p lib ⟨coreAMD64StringDisposeBase, w, f, mid, fs⟩
      (Handed H ⟨coreAMD64StringDisposeBase, w, f, mid, fs⟩ [below sp]
        fun _ heap => Since H [] [below sp] 0 old heap) := by
  have before : Since H [] [below sp] 0 old mid := by
    refine (Since.changes push ?_).parts ?_
    · simpa using taken_part taken (by region)
    · simpa using by region
  have taken := before.owned taken
  have text := text.since before ownTaken (by simpa using gap)
  have part : Part (w 4 - 4104#64, 4112) (below sp) := by
    rw [w4]
    region
  have low : Part (w 4 - 4104#64, 4104) (below sp) := .trans (.head (by decide)) part
  refine (leads_dispose (n := 0) (bs := []) host code heaps link df ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w7]
    exact own.toShown
  · exact taken_part taken low
  · rw [w7]
    exact gap.mono part
  · rw [w7]
    exact text
  · rintro t ⟨back, _, step⟩
    have step := step.parts (T := [below sp]) (by simpa using low)
    exact ⟨back, step.keeps, by simpa using before.before step (by simpa using Part.refl)⟩

set_option maxRecDepth 65536 in
/-- The strings of the state are returned and the function goes to the next pointer. -/
theorem advanced {last : Word} (site : Site p H params b r m) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H)))
    (now : Walking p H fs c r m a u heap) (new : NewState p H r heap)
    (end_ : readLE m (r 7 + 88#64) 8 = last)
    (next : ∀ u g heap', Later (user p) heap heap' → Walking p H fs c r m (a + 16#64) u heap' →
      Leads p lib ⟨if last = a + 16#64 then coreAMD64CheckBlockBase + 1382#64
        else coreAMD64CheckBlockBase + 1068#64, u, g, heap', fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1024#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stackTaken := now.step.owned site.stackTaken
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stateGap := site.stateGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  clear site
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, u3, u15, u14, state, reason, message,
    cursor⟩ := now
  have ⟨want, want'⟩ := wish
  have old : Later (user p) heap heap := .refl
  have low := taken_part stackTaken (show Part (r 4 - 344#64, 280) _ by region)
  have frame := taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region)
  have calls : H.Owned heap (r 4 + 18446744073709551272#64 - 4272#64) 4272 :=
    taken_part stackTaken (by region)
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropEmpty (old := heap) (sp := r 4 + 18446744073709551272#64)
    (d := r 4 - 96#64) host code heaps (w4 := by x_fact) (push := slot) (stack := by region)
    (taken := calls) (own := by region) (ownTaken := taken_part low (by region))
    (gap := by region) (text := new.message) (w7 := by simp only [↓readPut]; bv_omega))
    with q mid same keeps step1
  have copy1 := step1.copy low (by simpa using by region)
  replace saved := saved.copied host old (step1.copy frame (by simpa using by region))
  have reason1 := new.reason.since step1 (taken_part low (by region)) (by simpa using by region)
  have old2 : Later (user p) mid mid := .refl
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropEmpty (old := mid) (sp := r 4 + 18446744073709551272#64)
    (d := r 4 - 128#64) host code heaps (w4 := by x_fact) (push := slot) (stack := by region)
    (taken := step1.owned calls) (own := by region)
    (ownTaken := step1.owned (taken_part low (by region)))
    (gap := by region) (text := reason1) (w7 := by simp only [↓readPut]; bv_omega))
    with w out same keeps step2
  have copy2 := step2.copy (step1.owned low) (by simpa using by region)
  replace saved := saved.copied host old2
    (step2.copy (step1.owned frame) (by simpa using by region))
  have state : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
  have reason : readLE out (r 4 - 336#64) 8 = r 4 - 112#64 := by x_fact
  have message : readLE out (r 4 - 320#64) 8 = r 4 - 80#64 := by x_fact
  have cursor : readLE out (r 4 - 312#64) 8 = a := by x_fact
  have code := saved.code
  have code' := code .checkBlock
  x_run code' 1068 1382
  refine leads_pause (known := fun fin => Changes [(r 4 - 312#64, 8)] out fin ∧
    InsertSaved p fs r m fin ∧ Later (user p) m fin ∧ Later (user p) heap fin ∧
    readLE fin (r 4 - 344#64) 8 = r 4 - 136#64 ∧ readLE fin (r 4 - 336#64) 8 = r 4 - 112#64 ∧
    readLE fin (r 4 - 320#64) 8 = r 4 - 80#64 ∧ readLE fin (r 4 - 312#64) 8 = a + 16#64)
    ⟨by region, ?_, by assumption, by assumption, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    constructor <;> x_fact
  rintro fin ⟨stores, saved, later, old, state, reason, message, cursor⟩
  have step3 : Since H [] [(r 4 - 312#64, 8)] 0 out fin := .changes stores (by
    simpa using step2.owned (step1.owned (taken_part low (by region))))
  have all := ((step1.parts (T := [(r 4 - 16744#64, 16744)]) (by simpa using by region)).trans
    step2 (by simp) (by simpa using .inl (by region))).trans step3 (by simp)
    (by simpa using .inl (by region))
  have total := step.trans all (by simp) (by simpa using .inl (.inr .refl))
  refine next _ _ fin old ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, total,
    fresh.since all (by simpa using stateGap.mono (.head (by decide)))⟩, ?_, by x_fact,
    by x_fact, by x_fact, state, reason, message, cursor⟩
  constructor <;> simp only [↓readPut, want, want']

/-- One round of the loop. -/
theorem stepped {last : Word} (site : Site p H params b r m) (host : Host p lib fs)
    (cover : SetCover p lib H) (now : Walking p H fs c r m a u heap)
    (ref : TxRefAt (user p) a tx heap) (end_ : readLE m (r 7 + 88#64) 8 = last)
    (small : tx.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + (tx.body.inputs.val.length + 3))))
    (failed : ¬tx.CheckTransaction → ∀ u g heap,
      Failed p H fs (c + (tx.body.inputs.val.length + 3)) r m tx u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩ post)
    (next : tx.CheckTransaction → ∀ u g heap', Later (user p) heap heap' →
      Walking p H fs (c + (tx.body.inputs.val.length + 3)) r m (a + 16#64) u heap' →
      Leads p lib ⟨if last = a + 16#64 then coreAMD64CheckBlockBase + 1382#64
        else coreAMD64CheckBlockBase + 1068#64, u, g, heap', fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1068#64, u, g, heap, fs⟩ post := by
  refine from_there (stateBuilt site host now ref) fun w g mid ⟨now, new, w6, object, old⟩ => ?_
  refine called site host cover now new w6 object (ref.frozen old) small room failed
    fun ok u g heap' more now new => ?_
  exact advanced site host cover.heaps now new end_ fun u g fin last now =>
    next ok u g fin ((old.trans more).trans last) now

/-- The loop over the transactions. -/
theorem walked {xs : List Tx} {last : Word} (site : Site p H params b r m) (host : Host p lib fs)
    (cover : SetCover p lib H) (now : Walking p H fs c r m a u heap)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (space : a.toNat + 16 * (tx :: xs).length < 2 ^ 63)
    (end_ : readLE m (r 7 + 88#64) 8 = last)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (small : ∀ y ∈ tx :: xs, y.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + txCost (tx :: xs))))
    (failed : ∀ y ∈ tx :: xs, ¬y.CheckTransaction → ∀ d u g heap, d ≤ c + txCost (tx :: xs) →
      Failed p H fs d r m y u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩ post)
    (next : (∀ y ∈ tx :: xs, y.CheckTransaction) → ∀ a u g heap,
      Walking p H fs (c + txCost (tx :: xs)) r m a u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1382#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1068#64, u, g, heap, fs⟩ post := by
  induction xs generalizing tx a u g heap c with
  | nil =>
    have cost : txCost [tx] = tx.body.inputs.val.length + 3 := Nat.add_zero _
    rw [cost] at room next failed
    refine stepped site host cover now rows.1 end_ (small tx (.head _)) room
      (fun bad u g heap over => failed tx (.head _) bad _ u g heap (le_refl _) over)
      fun ok u g heap' _ now => ?_
    rw [ite_eq_left (show last = a + 16#64 from behind)]
    exact next (by simpa using ok) _ u g heap' now
  | cons y xs ih =>
    have cost : c + txCost (tx :: y :: xs) =
        c + (tx.body.inputs.val.length + 3) + txCost (y :: xs) := (Nat.add_assoc ..).symm
    rw [cost] at room next failed
    refine stepped site host cover now rows.1 end_ (small tx (.head _))
      (room.imp fun k all => ?_)
      (fun bad u g heap over => failed tx (.head _) bad _ u g heap (Nat.le_add_right ..) over)
      fun ok u g heap' old now => ?_
    · exact room_fewer (n := txCost (y :: xs)) (by rwa [Nat.add_assoc])
    rw [ite_eq_right fun eq => more_rows (by decide) space (behind.symm.trans eq)]
    refine ih now (rows.2.frozen old) (next_room space) (behind.trans ?_)
      (fun z mem => small z (.tail _ mem)) room (fun z mem => failed z (.tail _ mem))
      fun all => next (by simpa using ⟨ok, by simpa using all⟩)
    rw [BitVec.add_assoc]
    exact next_rows

set_option maxRecDepth 65536 in
/-- The checks of all transactions. -/
theorem transactions (site : Site p H params b r m) (host : Host p lib fs)
    (cover : SetCover p lib H) (now : Summing p H fs c b.txs.val.length r m u heap)
    (some : b.txs.val ≠ []) (room : ∃ k, H.room m (k + (c + txCost b.txs.val)))
    (failed : ¬b.AllCheckTransaction → ∀ tx d u g heap, d ≤ c + txCost b.txs.val →
      Failed p H fs d r m tx u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩ post)
    (next : b.AllCheckTransaction → ∀ u g heap, Stage p H fs (c + txCost b.txs.val) r m u heap →
      Wish r u → u 3 = r 7 → readLE heap (r 4 - 344#64) 8 = r 4 - 136#64 →
      Leads p lib ⟨coreAMD64CheckBlockBase + 1382#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 970#64, u, g, heap, fs⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨_, start, first', last, space, rows⟩ := site.txs
  change readLE m (r 7 + 80#64) 8 = start at first'
  simp only [BitVec.add_assoc, addLiterals] at last
  have each (y : Tx) (mem : y ∈ b.txs.val) : y.strippedSize < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (tx_small (by omega) mem) site.small
  unfold Block.AllCheckTransaction at failed next
  generalize b.txs.val = xs at *
  obtain ⟨tx, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, ⟨u15, first, count, size⟩, u3, u14,
    object, stream, again⟩ := now
  rw [first'] at again
  have ⟨want, want'⟩ := wish
  replace rows := rows.frozen later
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkBlock
  x_run code' 1068
  refine leads_pause (known := fun fin => Changes [(r 4 - 344#64, 40)] heap fin ∧
    InsertSaved p fs r m fin ∧ Later (user p) m fin ∧
    Rows (user p) (TxRefAt (user p)) 16 start (tx :: xs) fin ∧
    readLE fin (r 4 - 344#64) 8 = r 4 - 136#64 ∧ readLE fin (r 4 - 336#64) 8 = r 4 - 112#64 ∧
    readLE fin (r 4 - 320#64) 8 = r 4 - 80#64 ∧ readLE fin (r 4 - 312#64) 8 = start)
    ⟨by region, ?_, by assumption, by assumption, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, later, rows, state, reason, message, cursor⟩
  have step := store _ fin stores (by simpa using by region)
  refine walked (c := c) (a := start) site host cover ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩,
    later, step.1, step.2⟩, ?_, by x_fact, by x_fact, by x_fact, state, reason, message, cursor⟩
    rows space last rfl each room (fun y mem bad d u g heap le over =>
      failed (fun all => bad (all y mem)) y d u g heap le over) fun all a u g heap now =>
      next all u g heap now.toStage now.toWish now.u3 now.state
  constructor <;> simp only [↓readPut, want, want']

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
