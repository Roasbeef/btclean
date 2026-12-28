import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Invalid.Frame
import BtcLean.Impl.ISA.RV64.Chain.Invalid.NoteLibrary
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.SinceAlso
import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept
import BtcLean.Impl.ISA.RV64.WideFixed

/-!
  # The message about the tip in `InvalidChainFound` of Core on RV64

  The function reads the tip of the active chain from the end of its array.

  Checked claims:
  * `leads_secondNote`: the message changes only the stack below the saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {K : ChainPlace}
  {W : List (Word × Nat)} {cell t h array : Word} {n : Nat} {r u : Nat → Word} {mid : Memory}
  {post : State → Prop}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
-- Each of the two strings has its own branch and call.
/-- The second message releases the blocks of its two strings. -/
private theorem second_release (act : Linked p CoreActiveRV64.image mid)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (heaps : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 16720#64, 16720))
    (used : H.Owned mid (r 2 - 16720#64) 16720) {qa : Nat → Word} {ma : Memory}
    {hexSize timeSize : Nat} {hexBlocks timeBlocks : List (Word × Nat)}
    (held : FoundHeld cell K r qa) (hex_ : qa 18 = r 2 - 168#64)
    (short_ : qa 20 = r 2 - 152#64) (time_ : qa 9 = r 2 - 136#64)
    (short' : qa 21 = r 2 - 120#64) (ha : Since H [] [foundScratch r] 20 mid ma)
    (fa : Frozen p mid ma) (hexa : StringAt p H (r 2 - 168#64) hexSize hexBlocks ma)
    (timea : StringAt p H (r 2 - 136#64) timeSize timeBlocks ma)
    (hexNew : ∀ b ∈ hexBlocks, Unused H mid b) (timeNew : ∀ b ∈ timeBlocks, Unused H mid b)
    (clear : ∀ b ∈ timeBlocks, Apart b (r 2 - 168#64, 32))
    (distinct : ∀ b ∈ timeBlocks, ∀ c ∈ hexBlocks, Apart b c)
    (next : ∀ q heap, Since H [] [foundScratch r] 20 mid heap → Frozen p mid heap →
      FoundHeld cell K r q → Leads p lib ⟨coreRV64InvalidChainBase + 492#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64InvalidChainBase + 456#64, qa, ma⟩ post := by
  have linked : PLift (Linked p CoreActiveRV64.image mid) := ⟨act⟩
  have object (m' : Memory) (c : Nat) (h : Since H [] [foundScratch r] c mid m') :
      H.Owned m' (r 2 - 168#64) 32 :=
    used_part (h.owned used) (by region : Part (r 2 - 168#64, 32) (r 2 - 16720#64, 16720))
  suffices rest : ∀ qa ma, FoundHeld cell K r qa → qa 18 = r 2 - 168#64 →
      qa 20 = r 2 - 152#64 → Since H [] [foundScratch r] 20 mid ma →
      Frozen p mid ma → StringAt p H (r 2 - 168#64) hexSize hexBlocks ma →
      Leads p lib ⟨coreRV64InvalidChainBase + 474#64, qa, ma⟩ post by
    obtain ⟨spm, statem, guardm, keptm⟩ := held
    have codem := (linked.down.frozen fa) .invalidChain
    obtain ⟨_, d, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room', nonzero, own, live,
      off⟩⟩ := timea
    · have ptr' : readLE ma (r 2 - 136#64) 8 = r 2 - 120#64 := by
        rw [ptr, at_]
        bv_omega
      rv_run codem
      refine leads_branch (fun _ => ?_) fun differ => absurd (by bv_omega) differ
      exact rest _ _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
        (by rv_fact) ha fa hexa
    · have ne : d ≠ r 2 - 120#64 := fun eq =>
        heap_outside off (eq.trans (by bv_omega : r 2 - 120#64 = r 2 - 136#64 + 16#64))
      have new := timeNew (d, cap + 1) (by rw [one]; exact .head _)
      have mine : (d, cap + 1) ∈ timeBlocks := by rw [one]; exact .head _
      have ptr' : readLE ma (r 2 - 136#64) 8 = d := ptr
      have rooma : readLE ma (r 2 - 120#64) 8 = BitVec.ofNat 64 cap := by
        rw [show r 2 - 120#64 = r 2 - 136#64 + 16#64 by bv_omega]
        exact room'
      rv_run codem
      refine leads_branch (fun yes => absurd (yes.trans (by bv_omega)) ne) fun _ => ?_
      rv_run codem
      refine leads_handed (leads_delete (n := cap + 1) heaps (by simp only [↓readPut]; decide)
        ?_ ?_ ?_ ?_) keep fun qd md topd savesd _ release samed => ?_
      · simp only [↓readPut]
        have := stack
        region
      · simp only [↓readPut]
        rw [BitVec.ofNat_add]
      · unfold largeLimit at small
        omega
      · simp only [↓readPut]
        exact live
      simp only [↓readPut] at topd savesd release ⊢
      have since := Since.release release
      have hd : Since H [] [foundScratch r] 20 mid md :=
        ha.trans since
          (List.forall_mem_singleton.mpr ⟨Nat.succ_pos cap, new⟩)
          (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
      have own9 := object _ _ ha
      have gone : ∀ q ∈ [(d, cap + 1)] ++ [(r 2 - 336#64 - 4096#64, 4096)],
          Apart q (r 2 - 168#64, 32) := by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        exact ⟨clear _ mine, by region⟩
      have hexd : StringAt p H (r 2 - 168#64) hexSize hexBlocks md := by
        refine hexa.settled (fun _ lt => since.keeps.byte own9 (fun q mem => (gone q mem).reads) lt)
          fun d' k pos nonzero mem lives => since.blocks d' k pos nonzero lives
            (List.forall_mem_singleton.mpr ?_)
        exact (apart_ne (distinct _ mine _ mem) (Nat.succ_pos cap) pos).symm
      have fd : Frozen p mid md := fa.trans samed
      have spd : qd 2 = r 2 - 336#64 := topd
      have coded := (linked.down.frozen fd) .invalidChain
      exact rest _ _ ⟨spd, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
        hd fd hexd
  intro qa ma held9 hex_a short_a ha fa hexa
  obtain ⟨spa, statea, guarda, kepta⟩ := held9
  have codea := (linked.down.frozen fa) .invalidChain
  obtain ⟨_, d, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room', nonzero, own, live,
    off⟩⟩ := hexa
  · have ptr' : readLE ma (r 2 - 168#64) 8 = r 2 - 152#64 := by
      rw [ptr, at_]
      bv_omega
    rv_run codea
    refine leads_branch (fun _ => ?_) fun differ => absurd (by bv_omega) differ
    exact next _ _ ha fa ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · have ne : d ≠ r 2 - 152#64 := fun eq =>
      heap_outside off (eq.trans (by bv_omega : r 2 - 152#64 = r 2 - 168#64 + 16#64))
    have new := hexNew (d, cap + 1) (by rw [one]; exact .head _)
    have ptr' : readLE ma (r 2 - 168#64) 8 = d := ptr
    have rooma : readLE ma (r 2 - 152#64) 8 = BitVec.ofNat 64 cap := by
      rw [show r 2 - 152#64 = r 2 - 168#64 + 16#64 by bv_omega]
      exact room'
    rv_run codea
    refine leads_branch (fun yes => absurd (yes.trans (by bv_omega)) ne) fun _ => ?_
    rv_run codea
    refine leads_handed (leads_delete (n := cap + 1) heaps (by simp only [↓readPut]; decide)
      ?_ ?_ ?_ ?_) keep fun qd md topd savesd _ release samed => ?_
    · simp only [↓readPut]
      have := stack
      region
    · simp only [↓readPut]
      rw [BitVec.ofNat_add]
    · unfold largeLimit at small
      omega
    · simp only [↓readPut]
      exact live
    simp only [↓readPut] at topd savesd release ⊢
    have since := Since.release release
    have hd : Since H [] [foundScratch r] 20 mid md :=
      ha.trans since
        (List.forall_mem_singleton.mpr ⟨Nat.succ_pos cap, new⟩)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
    have fd : Frozen p mid md := fa.trans samed
    have spd : qd 2 = r 2 - 336#64 := topd
    have coded := (linked.down.frozen fd) .invalidChain
    exact next _ _ hd fd ⟨spd, by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
-- The message calls five functions and releases two strings, each with its own run.
/-- The second message of `InvalidChainFound` changes only the stack below the saved registers,
and the function goes on with the check for a long fork. -/
theorem leads_secondNote (host : Host p lib cell mid) (act : Linked p CoreActiveRV64.image mid)
    (notes : lib.Covers (noteLibrary H K.state W)) (heaps : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 16720#64, 16720))
    (used : H.Owned mid (r 2 - 16720#64) 16720)
    (fields : Shown p.readable 8 (K.state + 88#64, 16))
    (fieldsUsed : H.Owned mid (K.state + 88#64) 16)
    (fieldsClear : Apart (r 2 - 16720#64, 16720) (K.state + 88#64, 16))
    (first : readLE mid (K.state + 88#64) 8 = array)
    (last : readLE mid (K.state + 96#64) 8 = array + BitVec.ofNat 64 (8 * n))
    (some : 0 < n) (small : n < 2 ^ 31)
    (items : Shown p.readable 8 (array + BitVec.ofNat 64 (8 * (n - 1)), 8))
    (item : readLE mid (array + BitVec.ofNat 64 (8 * (n - 1))) 8 = t) (entry : t ≠ 0#64)
    (shown : Shown p.readable 8 (t, 152)) (hash : readLE mid t 8 = h)
    (nonzero : h ≠ 0#64) (digest : Shown p.readable 1 (h, 32))
    (apart : Apart (r 2 - 16720#64, 16720) (h, 32)) (held : FoundHeld cell K r u)
    (time_ : u 9 = r 2 - 136#64) (hex_ : u 18 = r 2 - 168#64)
    (short_ : u 20 = r 2 - 152#64) (short' : u 21 = r 2 - 120#64)
    (room : ∃ k, H.room mid (k + 20))
    (next : ∀ q heap, Since H [] [foundScratch r] 20 mid heap → Frozen p mid heap →
      FoundHeld cell K r q → Leads p lib ⟨coreRV64InvalidChainBase + 492#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64InvalidChainBase + 296#64, u, mid⟩ post := by
  obtain ⟨u2, u8, u19, kept⟩ := held
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have linked : PLift (Linked p CoreActiveRV64.image mid) := ⟨act⟩
  have before : PLift (H.Owned mid (r 2 - 16720#64) 16720) := ⟨used⟩
  have code' := act .invalidChain
  have fuller : BitVec.ofNat 64 (8 * n) ≠ 0#64 := by
    intro zero
    have := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at this
    omega
  have tail_ : array + BitVec.ofNat 64 (8 * n) - 8#64 = array + BitVec.ofNat 64 (8 * (n - 1)) := by
    have : BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n - 1)) + 8#64 := by
      rw [show 8 * n = 8 * (n - 1) + 8 from by omega, BitVec.ofNat_add]
    rw [this]
    bv_omega
  rv_run code'
  refine leads_branch (fun same => absurd same (by
    intro eq
    exact fuller (by bv_omega))) fun _ => ?_
  rv_run code'
  refine leads_branch (fun yes => absurd yes entry) fun _ => ?_
  rv_run code'
  refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
  rv_run code'
  refine leads_pause (known := fun m1 => Changes [(r 2 - 264#64, 32)] mid m1) (by region) ?_
  intro m1 st1
  have h1 : Since H [] [foundScratch r] 0 mid m1 :=
    (Since.changes st1 (List.forall_mem_singleton.mpr
      (used_part used (by region : Part (r 2 - 264#64, 32) (r 2 - 16720#64, 16720))))).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have f1 : Frozen p mid m1 := changes_frozen st1 (List.forall_mem_singleton.mpr
    (by have := stack; region : Owned p.readable p.writable 8 (r 2 - 264#64, 32)).write)
  rv_call (leads_copy (n := 32) (al := 1) (be := 1) host.bytes) with q2 m2 changes2 ⟨_, copied⟩
  have sp2 : q2 2 = r 2 - 336#64 := ‹q2 2 = _›
  have h2 : Since H [] [foundScratch r] 0 mid m2 := by
    refine h1.within (Since.changes changes2 ?_) ?_ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨used_part (h1.owned used) (by region : Part (r 2 + 18446744073709551416#64, 32)
        (r 2 - 16720#64, 16720)), used_part (h1.owned used) (by region :
          Part (r 2 - 336#64 - 4096#64, 4096) (r 2 - 16720#64, 16720))⟩
    · exact ⟨by region, by region⟩
  have f2 : Frozen p mid m2 := by
    refine f1.trans (changes_frozen changes2 ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have := stack
    exact ⟨(by region : Owned p.readable p.writable 8 (r 2 + 18446744073709551416#64, 32)).write,
      (by region : Owned p.readable p.writable 8 (r 2 - 336#64 - 4096#64, 4096)).write⟩
  have code2 := (linked.down.frozen f2) .invalidChain
  rv_run code2
  refine leads_handed (leads_noteString (state := K.state) (W := W) .hex (.inl rfl) notes
    (by simp only [↓readPut]; decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_) keep
    fun q3 m3 top3 saves3 _ out3 same3 => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h2.owned used) (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · simp only [NoteCall.Arguments, ↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h2.owned used) (by region : Part (r 2 + 18446744073709551448#64, 32)
      (r 2 - 16720#64, 16720))
  · simp only [↓readPut]
    region
  · exact h2.left (c := 0) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 16, by rwa [show k + 16 + (0 + 4) = k + 20 from by omega]⟩)
  simp only [↓readPut] at top3 saves3 out3 ⊢
  obtain ⟨step3, hexSize, hexBlocks, hexSmall, hexString, hexNew⟩ := out3
  have h3 : Since H [] [foundScratch r] 4 mid m3 := by
    refine h2.within step3 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have f3 : Frozen p mid m3 := f2.trans same3
  have tip3 : q3 22 = t := by rv_fact
  have copy3 : Copy mid m3 (K.state + 88#64) (K.state + 88#64) 16 :=
    h3.copy fieldsUsed (List.forall_mem_singleton.mpr (fieldsClear.mono (by region)))
  have first3 : readLE m3 (K.state + 88#64) 8 = array := by
    have := read_copied (copy_slice (o := 0) (k := 8) copy3 (by decide))
    simp only [BitVec.add_zero] at this
    exact this.trans first
  have last3 : readLE m3 (K.state + 96#64) 8 = array + BitVec.ofNat 64 (8 * n) := by
    have := read_copied (copy_slice (o := 8) (k := 8) copy3 (by decide))
    rw [show K.state + 88#64 + BitVec.ofNat 64 8 = K.state + 96#64 by bv_omega] at this
    exact this.trans last
  have state3 : q3 8 = K.state := by rv_fact
  have code3 := (linked.down.frozen f3) .invalidChain
  rv_run code3
  refine leads_pause (known := fun m3' => Changes [(r 2 - 316#64, 4)] m3 m3') (by region) ?_
  intro m3' stw
  have h3' : Since H [] [foundScratch r] 4 mid m3' :=
    h3.within (Since.changes stw (List.forall_mem_singleton.mpr
      (used_part (h3.owned used) (by region : Part (r 2 - 316#64, 4) (r 2 - 16720#64, 16720)))))
      (List.forall_mem_singleton.mpr (by region))
  have f3' : Frozen p mid m3' := f3.trans (changes_frozen stw (List.forall_mem_singleton.mpr
    (by have := stack; region : Owned p.readable p.writable 4 (r 2 - 316#64, 4)).write))
  refine leads_handed (leads_noteQuiet (state := K.state) (W := W) .double (.inl rfl) notes
    (by simp only [↓readPut]; decide) ?_ ?_ ?_ ?_) keep fun q4 m4 top4 saves4 _ step4 same4 => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h3'.owned used) (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · simp only [NoteCall.Arguments, ↓readPut]
    region
  · exact h3'.left (c := 4) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 12, by rwa [show k + 12 + (4 + 4) = k + 20 from by omega]⟩)
  simp only [↓readPut] at top4 saves4 step4 ⊢
  have h4 : Since H [] [foundScratch r] 8 mid m4 := by
    exact h3'.within step4 (List.forall_mem_singleton.mpr (by region))
  have f4 : Frozen p mid m4 := f3'.trans same4
  have sp4 : q4 2 = r 2 - 336#64 := top4
  have code4 := (linked.down.frozen f4) .invalidChain
  rv_run code4
  refine leads_handed (leads_noteQuiet (state := K.state) (W := W) .log (.inr (.inl rfl)) notes
    (by simp only [↓readPut]; decide) ?_ ?_ trivial
      ?_) keep fun q5 m5 top5 saves5 _ step5 same5 => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h4.owned used) (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · exact h4.left (c := 8) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 8, by rwa [show k + 8 + (8 + 4) = k + 20 from by omega]⟩)
  simp only [↓readPut] at top5 saves5 step5 ⊢
  have h5 : Since H [] [foundScratch r] 12 mid m5 := by
    exact h4.within step5 (List.forall_mem_singleton.mpr (by region))
  have f5 : Frozen p mid m5 := f4.trans same5
  have sp5 : q5 2 = r 2 - 336#64 := top5
  have code5 := (linked.down.frozen f5) .invalidChain
  rv_run code5 402
  simp only [double, Nat.reduceAdd]
  rv_run code5
  refine leads_pause (known := fun m6 => Changes [(r 2 - 304#64, 8)] m5 m6) (by region) ?_
  intro m6 st6
  have h6 : Since H [] [foundScratch r] 12 mid m6 :=
    h5.within (Since.changes st6 (List.forall_mem_singleton.mpr
      (used_part (h5.owned used) (by region : Part (r 2 - 304#64, 8) (r 2 - 16720#64, 16720)))))
      (List.forall_mem_singleton.mpr (by region))
  have f6 : Frozen p mid m6 := f5.trans (changes_frozen st6 (List.forall_mem_singleton.mpr
    (by have := stack; region : Owned p.readable p.writable 8 (r 2 - 304#64, 8)).write))
  refine leads_handed (leads_noteString (state := K.state) (W := W) .time (.inr rfl) notes
    (by simp only [↓readPut]; decide) ?_ ?_ trivial ?_ ?_ ?_ ?_) keep
    fun q7 m7 top7 saves7 _ out7 same7 => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h6.owned used) (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h6.owned used) (by region : Part (r 2 + 18446744073709551480#64, 32)
      (r 2 - 16720#64, 16720))
  · simp only [↓readPut]
    region
  · exact h6.left (c := 12) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k + 4, by rwa [show k + 4 + (12 + 4) = k + 20 from by omega]⟩)
  simp only [↓readPut] at top7 saves7 out7 ⊢
  obtain ⟨step7, timeSize, timeBlocks, timeSmall, timeString, timeNew⟩ := out7
  have h7 : Since H [] [foundScratch r] 16 mid m7 := by
    refine h6.within step7 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have f7 : Frozen p mid m7 := f6.trans same7
  have sp7 : q7 2 = r 2 - 336#64 := top7
  have code7 := (linked.down.frozen f7) .invalidChain
  rv_run code7
  refine leads_pause (known := fun m8 => Changes [(r 2 - 336#64, 16)] m7 m8 ∧
    readLE m8 (r 2 - 336#64) 8 = r 2 - 304#64 ∧ readLE m8 (r 2 - 328#64) 8 = r 2 - 136#64)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro m8 ⟨st8, first, second⟩
  have h8 : Since H [] [foundScratch r] 16 mid m8 :=
    h7.within (Since.changes st8 (List.forall_mem_singleton.mpr
      (used_part (h7.owned used) (by region : Part (r 2 - 336#64, 16) (r 2 - 16720#64, 16720)))))
      (List.forall_mem_singleton.mpr (by region))
  have f8 : Frozen p mid m8 := f7.trans (changes_frozen st8 (List.forall_mem_singleton.mpr
    (by have := stack; region : Owned p.readable p.writable 8 (r 2 - 336#64, 16)).write))
  have object (m' : Memory) (c : Nat) (h : Since H [] [foundScratch r] c mid m') :
      H.Owned m' (r 2 - 168#64) 32 :=
    used_part (h.owned used) (by region : Part (r 2 - 168#64, 32) (r 2 - 16720#64, 16720))
  have other (m' : Memory) (c : Nat) (h : Since H [] [foundScratch r] c mid m') :
      H.Owned m' (r 2 - 136#64) 32 :=
    used_part (h.owned used) (by region : Part (r 2 - 136#64, 32) (r 2 - 16720#64, 16720))
  have place : r 2 + 18446744073709551448#64 = r 2 - 168#64 := by bv_omega
  have place' : r 2 + 18446744073709551480#64 = r 2 - 136#64 := by bv_omega
  rw [place] at hexString
  rw [place'] at timeString
  have hex3 := hexString.since (Since.changes stw (List.forall_mem_singleton.mpr
    (used_part (h3.owned used) (by region : Part (r 2 - 316#64, 4) (r 2 - 16720#64, 16720)))))
    (object _ _ h3) (List.forall_mem_singleton.mpr (by region))
  have hex4 := hex3.since step4 (object _ _ h3')
    (List.forall_mem_singleton.mpr (by region))
  have hex5 := hex4.since step5 (object _ _ h4) (List.forall_mem_singleton.mpr (by region))
  have hex6 := hex5.since (Since.changes st6 (List.forall_mem_singleton.mpr
    (used_part (h5.owned used) (by region : Part (r 2 - 304#64, 8) (r 2 - 16720#64, 16720)))))
    (object _ _ h5) (List.forall_mem_singleton.mpr (by region))
  have hex7 := hex6.since step7 (object _ _ h6) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩)
  have hex8 := hex7.since (Since.changes st8 (List.forall_mem_singleton.mpr
    (used_part (h7.owned used) (by region : Part (r 2 - 336#64, 16) (r 2 - 16720#64, 16720)))))
    (object _ _ h7) (List.forall_mem_singleton.mpr (by region))
  have time8 := timeString.since (Since.changes st8 (List.forall_mem_singleton.mpr
    (used_part (h7.owned used) (by region : Part (r 2 - 336#64, 16) (r 2 - 16720#64, 16720)))))
    (other _ _ h7) (List.forall_mem_singleton.mpr (by region))
  refine leads_handed (leads_noteQuiet (state := K.state) (W := W) .print (.inr (.inr rfl)) notes
    (by simp only [↓readPut]; decide) ?_ ?_ ?_ ?_) keep fun q9 m9 top9 saves9 _ step9 same9 => ?_
  · simp only [↓readPut]
    have := stack
    region
  · simp only [↓readPut]
    exact used_part (h8.owned used) (by region : Part (r 2 - 336#64 - 16384#64, 16384)
      (r 2 - 16720#64, 16720))
  · simp only [NoteCall.Arguments, ↓readPut, place]
    have up : r 2 - 336#64 + 8#64 = r 2 - 328#64 := by bv_omega
    rw [up, first, second]
    have := stack
    exact ⟨⟨by region, hexSize, hexBlocks, hexSmall, hex8⟩, by region, by region, by region,
      by region, timeSize, timeBlocks, timeSmall, time8⟩
  · exact h8.left (c := 16) (d := 4) (by
      obtain ⟨k, all⟩ := room
      exact ⟨k, by rwa [show k + (16 + 4) = k + 20 from by omega]⟩)
  simp only [↓readPut] at top9 saves9 step9 ⊢
  have h9 : Since H [] [foundScratch r] 20 mid m9 := by
    exact h8.within step9 (List.forall_mem_singleton.mpr (by region))
  have f9 : Frozen p mid m9 := f8.trans same9
  have sp9 : q9 2 = r 2 - 336#64 := top9
  have hex9 := hex8.since step9 (object _ _ h8) (List.forall_mem_singleton.mpr (by region))
  have time9 := time8.since step9 (other _ _ h8) (List.forall_mem_singleton.mpr (by region))
  have state9 : q9 8 = K.state := by rv_fact
  have guard9 : q9 19 = cell := by rv_fact
  have hex_ : q9 18 = r 2 - 168#64 := by rv_fact
  have time_ : q9 9 = r 2 - 136#64 := by rv_fact
  have kept9 : Keeps [3, 4, 25, 26, 27] q9 r := by rv_keeps
  have code9 := (linked.down.frozen f9) .invalidChain
  have short9 : q9 20 = r 2 - 152#64 := by rv_fact
  have long9 : q9 21 = r 2 - 120#64 := by rv_fact
  have hexMid : ∀ b ∈ hexBlocks, Unused H mid b := fun b mem => (hexNew b mem).since h2
  have timeMid : ∀ b ∈ timeBlocks, Unused H mid b := fun b mem => (timeNew b mem).since h6
  refine second_release linked.down keep heaps stack before.down
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
    (by rv_fact) short9 (by rv_fact) long9 h9 f9 hex9 time9 hexMid timeMid
    (fun b mem => (timeNew b mem).apart (object _ _ h6))
    (fun b mem c other => (timeNew b mem).apart (hex6.used c other).2) next

end BtcLean.Impl.ISA.RV64.Chain
