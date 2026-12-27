import BtcLean.Impl.ISA.RV64.LoopTaps

/-!
  # Step gets the answer of verifyWitnessProgram for a tapscript on RV64

  Checked claims:
  * `Passing.taps`: the function returns an error exactly if an item for the script is
    longer than 520 bytes. Else the engine is ready for the tapscript, with the BIP341
    leaf hash and the BIP342 budget in the new Taproot data.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (TapData witnessBudget)
open BtcLean.Impl.ISA.RV64.WitnessStart (Ask Tapped Untouched)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex tapLeafHash)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {I : Word → Prop} {r : Nat → Word} {witness inputs : List (List UInt8)} {items : List Item}
  {key control script : List UInt8}
  {i n k room cap cost below e fee most more small depth fee' turn copy : Nat}

/-- The new Taproot data for the script. The memory `heap` is the one before the call, and
`out` is the present one. -/
structure TapReady (j : Job) (heap : Memory) (wit : Word) (witness : List (List UInt8))
    (script : List UInt8) (o : Word) (out : Memory) : Prop where
  /-- The object can be read and written. -/
  object : Span j.p.readable o 72 ∧ Span j.p.writable o 72
  /-- It is aligned and has an address. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0
  /-- It was free before the call. -/
  free : ∀ i < 72, ¬j.H.live heap (o + word i)
  /-- It is in use now. -/
  used : ∀ i < 72, j.H.live out (o + word i)
  /-- Its fields. -/
  data : TapData heap wit witness.length (stripAnnex witness).length
    (witnessBudget heap wit witness.length) o out
  /-- The leaf hash. -/
  leaf : ∀ i < 32, out (o + word 28 + word i) = ((tapLeafHash 0xc0 script).getD i 0).toBitVec

/-- The items for the script are the last ones of the list. -/
theorem tap_rest (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (same : (items.map Item.bytes).reverse = witness) :
    ∃ front rest, items = front ++ rest ∧ rest.map Item.bytes = inputs := by
  have before : ∃ rest, witness = stripAnnex witness ++ rest := by
    unfold stripAnnex
    split
    · rcases List.eq_nil_or_concat witness with rfl | ⟨init, last, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[last], by simp⟩
    · exact ⟨[], by simp⟩
  obtain ⟨annex, whole⟩ := before
  have all : items.map Item.bytes = (annex.reverse ++ [control, script]) ++ inputs := by
    have := congrArg List.reverse (same.trans whole)
    rw [List.reverse_reverse, List.reverse_append, split] at this
    simpa using this
  obtain ⟨front, rest, eq, -, two⟩ := List.map_eq_append_iff.mp all
  exact ⟨front, rest, eq, two⟩

/-- The words of the program are apart from all that the function changes. -/
theorem Passing.untouched {total : Nat} {program : List UInt8} {rs : List (Word × Nat)}
    (h : Passing j w back link n rs cost m heap) (S : Spare j w cap m) (deep : 640 ≤ w.a.depth)
    (top : 48 ≤ w.a.top) :
    Untouched { verifyAsk j w heap prog program wit items room cap with total := total } := by
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area := verify_area (w := w) deep
  have still := h.ready.holds.still
  have clear := h.ready.holds.clear
  have small := E.read.1
  have last : (j.pl.vm + 384, 32) ∈ stillWords j.pl.vm := .tail _ (.tail _ (.head _))
  have main_ : (j.pl.main, 24 * j.pl.rows) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 5) rfl
  refine ⟨?_, fun r mem => ?_⟩
  · change GoOwned _ _ ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ _ _ _ _
    rw [area]
    exact ((still _ last).after h.spent.grown).callee h.frames.frame (by omega) (by omega)
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact (S.extra r mem).2 _ (.inl last)
    · obtain rfl := List.mem_singleton.mp mem
      exact field_apart small 128 24 384 32 (by decide) (by decide)
  · have : r = (j.pl.vm + 296, 8) ∨ r = (j.pl.main, 24 * j.pl.rows) := by
      simpa [home, ground, verifyAsk] using mem
    rcases this with rfl | rfl
    · exact field_apart small 296 8 384 32 (by decide) (by decide)
    · exact (clear _ last _ main_).symm

/-- The call of verifyWitnessProgram for a tapscript. -/
theorem Passing.taps (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (S : Spare j w cap m) (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib small depth fee' turn copy)
    (V : WitnessHeld j.p j.pl.vm i prog key wit items room w.I heap)
    (same : (items.map Item.bytes).reverse = witness) (slim : inputs.length ≤ 1000)
    (P : readLE m (j.pl.vm + 392) 8 = prog ∧ readLE m (j.pl.vm + 384) 8 = 1)
    (old : j.ctx.sigVersion ≠ .tapscript) (done : w.pos = j.ctx.script.length)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top)
    (T : TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (384 + (w.a.depth - 640)) below e fee most
      more witness inputs key control script)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (early : earlyVerdict key control script = none)
    (rich : leafPrice j.H fee more control + (WitnessKeyHash.payCost j.H + (j.H.charge 96 +
      j.H.charge 24 + copy + j.H.charge 24)) ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word witness.length ∧
      r 13 = word room) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 768 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ ∃ o,
      TapReady j heap wit witness script o t.mem ∧
      ((t.regs 10 ≠ 0 ∧ (∃ x ∈ inputs, 520 < x.length) ∧
        Passing (j.tapped o) w back link n (spareRows j.pl cap ++ turnWords j.pl)
          (cost + leafPrice j.H fee more control +
            (j.H.charge 96 + j.H.charge 24 + copy + j.H.charge 24))
          (Loop.tapped j.pl.vm o m) t.mem) ∨
      (t.regs 10 = 0 ∧ (∀ x ∈ inputs, x.length ≤ 520) ∧ ∃ J arr text size rest,
        rest.map Item.bytes = inputs ∧ (∀ x, J x → ¬Hits (o, 72) x) ∧
        Verified (j.tapped o) w back link n cap (cost + leafPrice j.H fee more control +
            (j.H.charge 96 + j.H.charge 24 + copy + j.H.charge 24)) J arr text size script rest
          (Loop.tapped j.pl.vm o m) t.mem)))
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  refine h.leafs old S.table.1 done (by omega) top T sub guard (N.cached _ (by omega)) early
    (by omega) ret stack thread args fun v o text total size fits limit bytes A P2 => ?_
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have up : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) (by omega))
  have R := h.ready
  -- What the call has kept so far.
  have wide : GoSpent j.H w.a.sp [(j.pl.vm + 424, 8)] (leafPrice j.H fee more control) heap v.mem :=
    by
    have spent := A.spent
    rw [up] at spent
    refine spent_up h.frames.frame (by decide) h.frames.area.1 (spent.mono fun q mem => ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
    · exact ⟨q, .tail _ mem, 0, (BitVec.add_zero _).symm, by omega⟩
  have keep {q : Word × Nat} (own : GoOwned j.p j.H w.a w.I q.1 q.2 m)
      (away : Apart q (j.pl.vm + 424, 8)) : ∀ x, Hits q x → v.mem x = heap x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine wide.kept _ ((own.safe.2 i lt).grown h.spent.grown) fun p one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact Nat.le_of_not_lt (away _ hit)
  have S2 : Spare (j.tapped o) w cap (Loop.tapped j.pl.vm o m) := by
    have S' := Spare.tapped (j := j.under 256) (o := o)
      ⟨S.header, S.table, S.records, S.space, S.extra⟩ R old
    exact ⟨S'.header, S'.table, S'.records, S'.space, S'.extra⟩
  have N2 : VerifyNeeds (j.tapped o) lib small depth fee' turn copy :=
    ⟨N.code, N.deep, N.cached, N.turns, N.copies⟩
  have inputs_ : ∀ x, w.I x → v.mem x = heap x := fun x mem =>
    (P2.same x mem).trans ((R.tap_inputs mem).trans (h.same x mem).symm)
  have V2 := V.steady fun x mem => ⟨mem, inputs_ x mem⟩
  have small_ := E.read.1
  have list2 : ∀ x, Hits (j.pl.vm + 128, 24) x → v.mem x = Loop.tapped j.pl.vm o m x := fun x hit =>
    ((keep (R.late_own _ (.head _)) (field_apart small_ 128 24 424 8 (by decide) (by decide)) x
      hit).trans (listed x hit)).trans (tapped_kept (field_apart small_ 128 24 424 8 (by decide)
        (by decide)) x hit).symm
  have count2 : readLE v.mem (j.pl.vm + 296) 8 = word k :=
    (read_first (keep (R.late_own (j.pl.vm + 296, 8) (.tail _ (.head _)))
      (field_apart small_ 296 8 424 8 (by decide) (by decide))) (E.read.field 296 8 (by decide)).1
        le_rfl).trans count
  have H := P2.seated S2 list2 N2 V2 count2 few top
  obtain ⟨front, rest, parts, bytes_⟩ := tap_rest T.split same
  have length_ : (stripAnnex witness).length - 2 = rest.length := by
    have one := congrArg List.length T.split
    have two := congrArg List.length bytes_
    simp only [List.length_reverse, List.length_cons, List.length_map] at one two
    omega
  have words := A.words
  rw [length_] at words
  let B : Ask := { verifyAsk (j.tapped o) w v.mem prog key wit items room cap with total := total }
  have H' : WitnessStart.Seated B lib small depth fee' := ⟨⟨H.code, H.deep, H.witness⟩, H.stage,
    H.engine, H.few, H.before, H.list, H.records, H.space, H.mine, H.apart⟩
  have C := H'.chosen (t := v) rfl A.pc A.stack A.thread words
    ⟨bytes.1.mono fun x s => ⟨s.1, (sub x s.2).1⟩, fun i lt =>
      (inputs_ _ (sub _ (bytes.1.2 i lt).2).1).trans (bytes.2 i lt)⟩ ⟨fits, limit⟩ T.small
  have program {off : Nat} (low : off + 8 ≤ 32) :
      readLE v.mem (j.pl.vm + word (384 + off)) 8 = readLE m (j.pl.vm + word (384 + off)) 8 := by
    have := read_part (heap := v.mem) (m := m) (b := j.pl.vm + 384) (n := 32) (fun x hit =>
      (keep (R.holds.still _ (.tail _ (.tail _ (.head _)))) (field_apart small_ 384 32 424 8
        (by decide) (by decide)) x hit).trans (h.fields x (Part.head (by decide) x hit)))
      (E.read.field 384 32 (by decide)).1 (off := off) (k := 8) low
    rwa [show j.pl.vm + 384 + word off = j.pl.vm + word (384 + off) by
      rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]; rfl] at this
  have known : Tapped B prog v.mem := ⟨(program (off := 8) (by decide)).trans P.1, V.some.1,
    (program (off := 0) (by decide)).trans P.2⟩
  have left : j.H.room heap ≤ j.H.room v.mem + leafPrice j.H fee more control := wide.grown.room
  have long : (∃ x ∈ rest, 520 < x.bytes.length) → ∃ x ∈ inputs, 520 < x.length :=
    fun ⟨x, mem, lt⟩ => ⟨x.bytes, bytes_ ▸ List.mem_map_of_mem mem, lt⟩
  -- The bytes that the rest of the call changes were in use before the call.
  have down : Handler.Stage (callGround j w heap)
      ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ heap := by
    rw [verify_area (w := w) (by omega)]
    exact h.stage.callee (by omega) (by omega) rfl
  have live_ : ∀ q ∈ (w.a.sp - word 640 + word 392, 32) :: B.rs, Span (j.H.live heap) q.1 q.2 := by
    intro q mem
    have old_ {q : Word × Nat} (own : GoOwned j.p j.H w.a w.I q.1 q.2 m) :
        Span (j.H.live heap) q.1 q.2 := own.safe.mono fun x s => h.spent.grown.live x s.live
    rcases List.mem_cons.mp mem with rfl | mem
    · have := down.frame.slot (off := 8) (k := 32) (show 40 ≤ 48 by decide)
      rw [BitVec.add_assoc] at this
      exact this.mono fun _ s => s.live
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact old_ (S.extra q mem).1
      · obtain rfl := List.mem_singleton.mp mem
        exact old_ (R.late_own _ (.head _))
    · have : q = (j.pl.vm + 296, 8) ∨ q = (j.pl.main, 24 * j.pl.rows) := by
        simpa [home, ground, verifyAsk, B, Job.tapped] using mem
      rcases this with rfl | rfl
      · exact old_ (R.late_own _ (.tail _ (.head _)))
      · exact old_ (R.late_own _ (.tail _ (.tail _ (.head _))))
  have finish {t : State} {price : Nat} (s : GoSpent j.H (w.a.sp - word 640 + word 384)
      ((w.a.sp - word 640 + word 392, 32) :: B.rs) price v.mem t.mem) :
      TapReady j heap wit witness script o t.mem := by
    have kept (i : Nat) (lt : i < 72) : t.mem (o + word i) = v.mem (o + word i) := by
      refine s.kept _ (GoHeap.fresh_safe down.frame.used.whole (A.free i lt) (A.used i lt))
        fun q mem => Nat.le_of_not_lt fun hit => ?_
      obtain ⟨l, lt', eq⟩ := Hits.offset (r := q) hit
      exact A.free i lt (eq ▸ (live_ q mem).2 l lt')
    refine ⟨A.object, A.place, A.free, fun i lt => s.grown.live _ (A.used i lt),
      A.data.moved fun i lt => kept i (by omega), fun i lt => ?_⟩
    have := kept (28 + i) (by omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this.trans (A.leaf i lt)
  have slim_ : rest.length ≤ 1000 := by rwa [← bytes_, List.length_map] at slim
  refine C.taps H' parts slim_ known (P2.untouched S2 (by omega) top)
    (show btcdRV64EngineStepBase + word 768 &&& ~~~1 = btcdRV64EngineStepBase + word 768 by decide)
    (copy := copy)
    (N.copies _ slim_) ?_
    (fun t K arr capacity short St => ?_) fun t bad L some_ => ?_
  · change _ ≤ j.H.room v.mem
    unfold Ask.tapPrice
    change j.H.charge 96 + j.H.charge 24 + copy + j.H.charge 24 ≤ _
    omega
  · obtain ⟨pc, sp, g, nil, J, new, D⟩ := P2.started S2 (by omega) slim_ St
    refine .done ⟨pc, sp, g, o, finish St.leaves.2.2.2, .inr ⟨nil, ?_, J,
      arr, text, size, rest, bytes_, fun x mem hit => ?_, D⟩⟩
    swap
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      rcases new _ mem with free | ⟨q, one, hit⟩
      · exact free (A.used i lt)
      · obtain ⟨l, lt', eq⟩ := hit.offset
        exact A.free i lt (eq ▸ (live_ q (.tail _ (List.mem_append_left _
          (List.mem_append_left _ one)))).2 l lt')
    rw [← bytes_]
    intro x mem
    obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
    exact short y one
  · obtain ⟨pc, sp, g, D⟩ := P2.leaves (prog := prog) (program := key) (wit := wit)
      (items := items) (room := room) S2 (by omega) L
    exact .done ⟨pc, sp, g, o, finish L.2.2.2, .inl ⟨some_, long bad, D⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
