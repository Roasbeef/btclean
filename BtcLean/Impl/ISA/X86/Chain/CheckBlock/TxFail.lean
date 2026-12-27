import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Dropping
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Printing
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Quartet
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Refused
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.X86.Chain.PrintedTexts

/-!
  # The rejection of a block with a bad transaction in CheckBlock of Core on x86-64

  The function copies the reason of the transaction and prints its hash and its message
  into a new message. Six strings exist at the end.

  Checked claims:
  * `message`: the rejection records the code `BLOCK_CONSENSUS` in the state and comes to
    the common end with the result false.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Desk FreshState Later RejectedState Since StringAt Text Texts
  TxRefAt below shown_slice taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {c d : Nat} {g : Flags}
  {tx : Tx}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551272#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by region

/-- A string survives the store of the return address. -/
private theorem string_pushed {a v : Word} {n : Nat} {bs : List (Word × Nat)}
    (h : StringAt (user p) H a n bs m) (taken : H.Owned m a 32)
    (own : H.Owned m (r 4 - 352#64) 8) (gap : Apart (r 4 - 352#64, 8) (a, 32)) :
    StringAt (user p) H a n bs (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by
  have stores : Changes [(r 4 - 352#64, 8)] m (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by
    region
  exact h.since (.changes stores (by simpa using own)) taken (by simpa using gap)

/-- A place in the frame is a part of the ranges of the function. -/
theorem frame_part {a : Word} {k : Nat} (part : Part (a, k) (r 4 - 16744#64, 16744)) :
    ∃ q ∈ ranges r, Part (a, k) q := ⟨_, .tail _ (.head _), part⟩

/-- The places of the state, of the reason and of the message. -/
theorem message_places (site : Site p H params b r m) :
    Desk (user p) H (ranges r) (r 4 - 344#64) (r 6) (r 4 - 264#64) (r 4 - 168#64) m ∧
      Deep p H (ranges r) (r 4 - 344#64) (r 6) (r 4 - 264#64) (r 4 - 168#64) m := by
  have stack := site.stack
  have taken := site.stackTaken
  have gap := site.stateGap
  have ⟨state, stateTaken, _, _, _⟩ := site.state
  change Owned (reads p) (writes p) 8 _ at state
  have low : r 4 - 344#64 - 4272#64 = r 4 - 4616#64 := by
    rw [BitVec.sub_sub]
    rfl
  have low' : r 4 - 344#64 - 4288#64 = r 4 - 4632#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  · constructor
    case stackIn => exact frame_part (by rw [low]; region)
    case stateIn => exact ⟨_, .head _, .refl⟩
    case oneIn => exact frame_part (by region)
    case twoIn => exact frame_part (by region)
    case stack => rw [low]; change Owned (reads p) (writes p) _ _; region
    case one => change Owned (reads p) (writes p) _ _; region
    case two => change Owned (reads p) (writes p) _ _; region
    all_goals
      try rw [low]
      first
        | exact state
        | exact stateTaken
        | exact taken_part taken (by region)
        | region
  · constructor
    case inside => exact frame_part (by rw [low']; region)
    all_goals rw [low']
    case taken => exact taken_part taken (by region)
    all_goals region

set_option maxRecDepth 65536 in
/-- The copy of the message and the text of the hash. -/
theorem messageHalf (site : Site p H params b r m) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) (makers : lib.Covers (makerLibrary H))
    (now : Failed p H fs d r m tx u heap) (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 1247#64) fs fun u heap =>
        ∃ x y z t, Quartet r x y z t ∧ Printing p H fs (d + 5) [t, z, y, x] r m u heap) := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, ⟨a, cursor, ref⟩, rejected, short⟩ := now
  obtain ⟨x, y, x1, y1, xs, ys, strings⟩ := rejected.live short step
    (taken_part stackTaken (by region))
  have result := rejected.result
  replace x1 : x.at_ = r 4 - 128#64 := by rw [x1]; bv_omega
  replace y1 : y.at_ = r 4 - 96#64 := by rw [y1]; bv_omega
  have code := saved.code
  have code' := code .checkBlock
  x_run code' 1217
  x_run code' 1217
  refine leads_pause (known := fun mid => Changes [(r 4 - 328#64, 8)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 328#64) 8 = r 4 - 96#64 ∧
    readLE mid (r 4 - 312#64) 8 = a ∧ TxRefAt (user p) a tx mid)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by assumption⟩ ?_
  · obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    constructor <;> x_fact
  clear code' code later cursor ref result saved
  rintro mid ⟨stores, saved, later, spot, cursor, ref⟩
  have step0 : Since H [] [(r 4 - 328#64, 8)] 0 heap mid := .changes stores (by
    simpa using strings.step.owned (taken_part stackTaken (by region)))
  replace fresh := fresh.since step0 (by simpa using stateGap.mono (by region))
  replace strings := strings.quiet step0 (by simpa using .inr (by region))
    (by simpa [x1, y1] using ⟨by region, by region⟩)
  clear step0 stores
  have low := taken_part stackTaken (show Part (r 4 - 344#64, 40) _ by region)
  have frame := taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region)
  have old : Later (user p) mid mid := .refl
  have low1 := strings.step.owned low
  have frame1 := strings.step.owned frame
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_copyText (sp := r 4 + 18446744073709551272#64) (w4 := by x_fact) (push := slot)
    (d := r 4 - 200#64) (h := strings) (own := by region)
    (taken := taken_part stackTaken (by region)) (inside := frame_part (by region)) (host := host)
    (linked := code) (heaps := heaps) (mem := .head _) (x1 := y1) (small := ys) (stack := by region)
    (stackTaken := taken_part stackTaken (by region)) (stackIn := frame_part (by region))
    (gap := by region) (source := by region) (off := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1]
      exact ⟨⟨by region, by region⟩, by region, by region⟩)
    (room := strings.room room 1 (by omega)) (w7 := by simp only [↓readPut]; bv_omega)
    (w6 := by simp only [↓readPut]; bv_omega)) with q out same keeps ⟨step1, z, z1, zs, now⟩
  have copy1 := step1.copy low1 (by simpa using ⟨by region, by region⟩)
  replace saved := saved.copied host old
    (step1.copy frame1 (by simpa using ⟨by region, by region⟩))
  replace fresh := fresh.since step1 (by
    simpa using ⟨stateGap.mono (by region), stateGap.mono (by region)⟩)
  replace spot : readLE out (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
  replace cursor : readLE out (r 4 - 312#64) 8 = a := by x_fact
  clear old low1 frame1 copy1 step1
  have low2 := now.step.owned low
  have frame2 := now.step.owned frame
  obtain ⟨⟨shown, fixed⟩, e, ptr, object⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have hash : Shown (reads p) 1 (e + 57#64, 32) :=
    shown_slice object.object.shown (o := 57) (k := 32) (by decide)
  have old : Later (user p) out out := .refl
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_madeText (a := .hash) (sp := r 4 + 18446744073709551272#64) (w4 := by x_fact)
    (push := slot) (d := r 4 - 232#64) (h := now) (own := by region)
    (taken := taken_part stackTaken (by region)) (inside := frame_part (by region))
    (cover := makers) (stack := by region) (stackTaken := taken_part stackTaken (by region))
    (stackIn := frame_part (by region)) (gap := by region) (off := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩)
    (args := by simpa only [MakerArguments, ↓readPut] using hash)
    (room := now.room room 4 (by omega)) (w7 := by simp only [↓readPut]; bv_omega))
    with q fin same keeps ⟨step2, t, t1, ts, strings⟩
  have copy2 := step2.copy low2 (by simpa using ⟨by region, by region⟩)
  replace saved := saved.copied host old
    (step2.copy frame2 (by simpa using ⟨by region, by region⟩))
  replace fresh := fresh.since step2 (by
    simpa using ⟨stateGap.mono (by region), stateGap.mono (by region)⟩)
  replace spot : readLE fin (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
  exact reached ⟨x, y, z, t, ⟨x1, y1, by rw [z1]; bv_omega, by rw [t1]; bv_omega, xs, ys,
    by omega, ts⟩, saved, ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, spot,
    by assumption, fresh, strings⟩

set_option maxRecDepth 65536 in
/-- The message, the copy of the reason, and the rejection of the block. -/
theorem messageDone (site : Site p H params b r m) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) (makers : lib.Covers (makerLibrary H))
    {x y z t : Text} (four : Quartet r x y z t)
    (now : Printing p H fs (d + 5) [t, z, y, x] r m u heap)
    (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1247#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 1323#64) fs fun u heap =>
        ∃ v e, v.at_ = r 4 - 264#64 ∧ e.at_ = r 4 - 168#64 ∧
          Dropping p H fs (d + 12) [v, e, t, z, y, x] r m u heap) := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨saved, ⟨u4, u5, df⟩, u13, u15, spot, later, fresh, strings⟩ := now
  obtain ⟨x1, y1, z1, t1, xs, ys, zs, ts⟩ := four
  have low := taken_part stackTaken (show Part (r 4 - 344#64, 40) _ by region)
  have frame := taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region)
  have low1 := strings.step.owned low
  have frame1 := strings.step.owned frame
  have old : Later (user p) heap heap := .refl
  have texts := site.format.frozen later
  have first : ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 4 - 232#64) n bs heap :=
    ⟨_, _, ts, t1 ▸ strings.live t (by simp)⟩
  have second : ∃ n bs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 4 - 200#64) n bs heap :=
    ⟨_, _, zs, z1 ▸ strings.live z (by simp)⟩
  have firstOwn : Shown (reads p) 8 (r 4 - 232#64, 32) := by region
  have secondOwn : Shown (reads p) 8 (r 4 - 200#64, 32) := by region
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  have texts : Literals p coreAMD64TransactionFormatBase coreAMD64TransactionFormat _ := texts
  x_heap (leads_madeText (a := .pair) (sp := r 4 + 18446744073709551272#64) (w4 := by x_fact)
    (push := slot) (d := r 4 - 168#64) (h := strings) (own := by region)
    (taken := taken_part stackTaken (by region)) (inside := frame_part (by region))
    (cover := makers) (stack := by region) (stackTaken := taken_part stackTaken (by region))
    (stackIn := frame_part (by region)) (gap := by region) (off := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩, by region,
        by region⟩)
    (args := by
      simp only [MakerArguments, ↓readPut]
      refine ⟨⟨by rfl, texts⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [show r 4 + 18446744073709551384#64 = r 4 - 232#64 by bv_omega]
        exact firstOwn
      · rw [show r 4 + 18446744073709551384#64 = r 4 - 232#64 by bv_omega]
        obtain ⟨n, bs, small, string⟩ := first
        exact ⟨n, bs, small, string_pushed string (strings.step.owned
          (taken_part stackTaken (by region))) (strings.step.owned
          (taken_part stackTaken (by region))) (by region)⟩
      · rw [show r 4 + 18446744073709551416#64 = r 4 - 200#64 by bv_omega]
        exact secondOwn
      · rw [show r 4 + 18446744073709551416#64 = r 4 - 200#64 by bv_omega]
        obtain ⟨n, bs, small, string⟩ := second
        exact ⟨n, bs, small, string_pushed string (strings.step.owned
          (taken_part stackTaken (by region))) (strings.step.owned
          (taken_part stackTaken (by region))) (by region)⟩)
    (room := strings.room room 4 (by omega)) (w7 := by simp only [↓readPut]; bv_omega))
    with q out same keeps ⟨step1, e, e1, es, now⟩
  have copy1 := step1.copy low1 (by simpa using ⟨by region, by region⟩)
  replace saved := saved.copied host old
    (step1.copy frame1 (by simpa using ⟨by region, by region⟩))
  replace fresh := fresh.since step1 (by
    simpa using ⟨stateGap.mono (by region), stateGap.mono (by region)⟩)
  replace spot : readLE out (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
  replace e1 : e.at_ = r 4 - 168#64 := by rw [e1]; bv_omega
  clear old low1 frame1 copy1 step1
  replace strings := now
  clear now
  have code := saved.code
  have code' := code .checkBlock
  x_run code' 1299
  refine leads_pause (known := fun mid => Changes [(r 4 - 344#64, 8)] out mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 328#64) 8 = r 4 - 96#64 ∧
    readLE mid (r 4 - 344#64) 8 = r 4 - 128#64)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact⟩ ?_
  · obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    constructor <;> x_fact
  clear code' code later spot saved
  rintro mid ⟨stores, saved, later, spot, spot'⟩
  have step0 : Since H [] [(r 4 - 344#64, 8)] 0 out mid := .changes stores (by
    simpa using strings.step.owned (taken_part stackTaken (by region)))
  replace fresh := fresh.since step0 (by simpa using stateGap.mono (by region))
  replace strings := strings.quiet step0 (by simpa using .inr (by region))
    (by simpa [x1, y1, z1, t1, e1] using
      ⟨by region, by region, by region, by region, by region⟩)
  clear step0 stores
  have old : Later (user p) mid mid := .refl
  have low1 := strings.step.owned low
  have frame1 := strings.step.owned frame
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_copyText (sp := r 4 + 18446744073709551272#64) (w4 := by x_fact) (push := slot)
    (d := r 4 - 264#64) (h := strings) (own := by region)
    (taken := taken_part stackTaken (by region)) (inside := frame_part (by region)) (host := host)
    (linked := code) (heaps := heaps) (x := x) (mem := by simp) (x1 := x1) (small := xs)
    (stack := by region)
    (stackTaken := taken_part stackTaken (by region)) (stackIn := frame_part (by region))
    (gap := by region) (source := by region) (off := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1, e1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
        ⟨by region, by region⟩, by region, by region⟩)
    (room := strings.room room 1 (by omega)) (w7 := by simp only [↓readPut]; bv_omega)
    (w6 := by simp only [↓readPut]; bv_omega)) with q fin same keeps ⟨step2, v, v1, vs, now⟩
  have copy2 := step2.copy low1 (by simpa using ⟨by region, by region⟩)
  replace saved := saved.copied host old
    (step2.copy frame1 (by simpa using ⟨by region, by region⟩))
  replace fresh := fresh.since step2 (by
    simpa using ⟨stateGap.mono (by region), stateGap.mono (by region)⟩)
  replace spot : readLE fin (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
  replace spot' : readLE fin (r 4 - 344#64) 8 = r 4 - 128#64 := by x_fact
  replace v1 : v.at_ = r 4 - 264#64 := by rw [v1]; bv_omega
  clear old low1 frame1 copy2 step2
  replace strings := now
  clear now
  have old : Later (user p) fin fin := .refl
  have low1 := strings.step.owned low
  have frame1 := strings.step.owned frame
  have ⟨desk, deep⟩ := message_places site
  simp only [subLiteral] at desk deep
  have code := saved.code
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_invalidAmong (code := 1#64) .block host code heaps (w4 := by x_fact)
    (push := slot) (desk := desk) (deep := deep) (h := strings)
    (x1 := by rw [v1]; bv_omega) (y1 := by rw [e1]; bv_omega)
    (inX := by simp) (inY := by simp) (away := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1, e1, v1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
        ⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩⟩)
    (small := ⟨by rw [vs]; exact xs, es⟩) (fresh := fresh) (room := strings.room room 2 (by omega))
    (few := by decide)) with q out same keeps ⟨q0, step3, record⟩
  have copy3 := step3.copy low1 (by simpa using ⟨by region, by region⟩)
  replace saved := saved.copied host old
    (step3.copy frame1 (by simpa using ⟨by region, by region⟩))
  replace spot : readLE out (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
  replace spot' : readLE out (r 4 - 344#64) 8 = r 4 - 128#64 := by x_fact
  exact reached ⟨v, e, v1, e1, saved, by x_fact, q0, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, spot, spot', by assumption, record⟩

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
