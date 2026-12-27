import BtcLean.Impl.ISA.RV64.LoopCrossNeeds
import BtcLean.Impl.ISA.RV64.LoopCrossed
import BtcLean.Impl.ISA.RV64.LoopTapStart
import BtcLean.Impl.ISA.RV64.TreePathCrowded

/-!
  # Step gets the error for a tapscript with too many items on RV64

  Checked claims:
  * `Passing.crossing`: the state of Step meets the premises for a call with any number of items.
  * `Passing.crowded`: for a tapscript that starts with more than 1,000 items,
    verifyWitnessProgram returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessStart (Ask LongNeeds Tapped)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {I : Word → Prop} {r : Nat → Word} {witness inputs : List (List UInt8)} {items : List Item}
  {program key control script : List UInt8} {rs : List (Word × Nat)}
  {i n k room cap cost below e fee most more small depth fee' turn copy d rate total : Nat}

/-- What the call takes from the heap at most until the error for `size` items. -/
def crowdPrice (H : GoHeap) (fee more rate size : Nat) (control : List UInt8) : Nat :=
  leafPrice H fee more control + (H.charge 96 + (H.charge 24 + 3 * size * rate) + H.charge 24)

/-- The state of Step meets the premises for a call with any number of items. -/
theorem Passing.crossing (h : Passing j w back link n rs cost m heap) (F : Freed j w)
    (C : CrossNeeds j lib e depth fee d rate) (top : 48 ≤ w.a.top)
    (W : Witnessed j.p (headless j.pl.vm w.I) heap wit items) :
    LongNeeds { verifyAsk j w heap prog program wit items room cap with total := total } lib e
      depth fee d rate := by
  have area : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have deep := C.deep
  have old : Primed (j.under 256) w m := h.ready.toPrimed
  have extra := F.extra _ _ h.extra
  exact {
    three := C.three
    code := fun K m' main rows same => C.code
      ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, K, w.conds, w.room⟩ m' main rows
      (j.steady _ _ _ _ extra same)
    needs := fun K m' same => C.stack K m' (j.steady _ _ _ _ extra same)
    witness := W
    header := by
      change GoOwned _ _ ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ _ _ _ _
      rw [verify_area (w := w) (by omega)]
      exact (old.header_owned.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
    guard := F.guard
    grows := C.grows
    price := C.price
    deep := by
      change 360 ≤ w.a.depth - 640 ∧ 112 + d ≤ w.a.depth - 640
      omega }

/-- For a tapscript that starts with more than 1,000 items the function returns an error. -/
theorem Passing.crowded (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (S : Spare j w j.pl.count m) (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib small depth fee' turn copy) (F : Freed j w)
    (L : CrossNeeds j lib small depth fee' d rate)
    (V : WitnessHeld j.p j.pl.vm i prog key wit items room w.I heap)
    (W : Witnessed j.p (headless j.pl.vm w.I) heap wit items)
    (same : (items.map Item.bytes).reverse = witness) (many : 1000 < inputs.length)
    (thin : items.length < 2 ^ 28)
    (P : readLE m (j.pl.vm + 392) 8 = prog ∧ readLE m (j.pl.vm + 384) 8 = 1)
    (old : j.ctx.sigVersion ≠ .tapscript) (done : w.pos = j.ctx.script.length)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top)
    (T : TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (384 + (w.a.depth - 640)) below e fee most
      more witness inputs key control script)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (cached : writerAssert.Cached j.p j.H heap) (early : earlyVerdict key control script = none)
    (rich : crowdPrice j.H fee more rate inputs.length control ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word witness.length ∧
      r 13 = word room) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 768 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 ≠ 0 ∧
      GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: crossWords j.pl)
        (crowdPrice j.H fee more rate inputs.length control) heap t.mem)
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  unfold crowdPrice at rich ⊢
  refine h.leafs old S.table.1 done (by omega) top T sub guard cached early
    (by omega) ret stack thread args fun v o text total size fits limit bytes A P2 => ?_
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have up : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) (by omega))
  have R := h.ready
  -- What the call has kept so far.
  have spent := A.spent
  rw [up] at spent
  have low : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: crossWords j.pl)
      (leafPrice j.H fee more control) heap v.mem := spent.mono fun q mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .tail _ (.tail _ (.head _)), 0, (BitVec.add_zero _).symm, le_rfl⟩
  have wide : GoSpent j.H w.a.sp [(j.pl.vm + 424, 8)] (leafPrice j.H fee more control) heap v.mem :=
    spent_up h.frames.frame (by decide) h.frames.area.1 (spent.mono fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 40 by decide⟩
      · exact ⟨q, .tail _ mem, 0, (BitVec.add_zero _).symm, by omega⟩)
  have keep {q : Word × Nat} (own : GoOwned j.p j.H w.a w.I q.1 q.2 m)
      (away : Apart q (j.pl.vm + 424, 8)) : ∀ x, Hits q x → v.mem x = heap x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine wide.kept _ ((own.safe.2 i lt).grown h.spent.grown) fun p one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact Nat.le_of_not_lt (away _ hit)
  have S2 : Spare (j.tapped o) w j.pl.count (Loop.tapped j.pl.vm o m) := by
    have S' := Spare.tapped (j := j.under 256) (o := o)
      ⟨S.header, S.table, S.records, S.space, S.extra⟩ R old
    exact ⟨S'.header, S'.table, S'.records, S'.space, S'.extra⟩
  have N2 : VerifyNeeds (j.tapped o) lib small depth fee' turn copy :=
    ⟨N.code, N.deep, N.cached, N.turns, N.copies⟩
  have L2 : CrossNeeds (j.tapped o) lib small depth fee' d rate :=
    ⟨L.three, L.code, L.stack, L.grows, L.price, L.deep⟩
  have inputs_ : ∀ x, w.I x → v.mem x = heap x := fun x mem =>
    (P2.same x mem).trans ((R.tap_inputs mem).trans (h.same x mem).symm)
  have V2 := V.steady fun x mem => ⟨mem, inputs_ x mem⟩
  have W2 : Witnessed j.p (headless j.pl.vm w.I) v.mem wit items :=
    W.kept fun x mem => ⟨mem, inputs_ x mem.1⟩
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
  let B : Ask := { verifyAsk (j.tapped o) w v.mem prog key wit items room j.pl.count with
    total := total }
  have H' : WitnessStart.Seated B lib small depth fee' := ⟨⟨H.code, H.deep, H.witness⟩, H.stage,
    H.engine, H.few, H.before, H.list, H.records, H.space, H.mine, H.apart⟩
  have F2 : Freed (j.tapped o) w := ⟨F.extra, F.guard⟩
  have Q : LongNeeds B lib small depth fee' d rate := P2.crossing F2 L2 top W2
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
  have size_ : rest.length = inputs.length := by rw [← bytes_, List.length_map]
  have total_ : rest.length ≤ items.length := by rw [parts, List.length_append]; omega
  refine C.crowds H' Q parts (by omega) (by omega) known
    (P2.untouched S2 (by omega) top)
    (show btcdRV64EngineStepBase + word 768 &&& ~~~1 = btcdRV64EngineStepBase + word 768 by decide)
    ?_ fun t leaves bad => ?_
  · change _ ≤ j.H.room v.mem
    unfold Ask.crowdPrice
    change j.H.charge 96 + (j.H.charge 24 + 3 * rest.length * rate) + j.H.charge 24 ≤ _
    rw [size_]
    omega
  obtain ⟨pc, sp, g, last⟩ := leaves
  refine .done ⟨pc, sp.trans up, g, bad, low.trans ?_⟩
  have base : w.a.sp - word 640 + word 392 = w.a.sp - word 256 + word 8 := by
    rw [← up, BitVec.add_assoc]
    rfl
  change GoSpent j.H (w.a.sp - word 640 + word 384)
    ((w.a.sp - word 640 + word 392, 32) :: B.longWrites) _ v.mem t.mem at last
  rw [up, base, WitnessStart.Ask.crowdPrice, size_] at last
  refine last.mono fun q mem => ?_
  have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, 0, zero _, show 0 + 32 ≤ 40 by decide⟩
  refine ⟨q, .tail _ ?_, 0, zero _, by omega⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · change q ∈ spareRows j.pl j.pl.count at mem
      simp [spareRows] at mem
    · exact List.mem_singleton.mp mem ▸ .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ mem))

end BtcLean.Impl.ISA.RV64.Loop
