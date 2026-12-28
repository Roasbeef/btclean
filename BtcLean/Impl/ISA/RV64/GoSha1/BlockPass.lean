import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.GoSha1.BlockRun
import BtcLean.Impl.ISA.RV64.Reflect.WideStretch
import BtcLean.Impl.ISA.RV64.WideLimit
import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # The rounds of btcd's SHA-1 block function on RV64

  Checked claims:

  * from any state before the rounds of a block, the function computes the
    working variables after the last round, whose sums with the old chaining
    words are the result of the compression function in `BtcLean/Crypto`
  * it only writes to the slots for the message schedule, and it keeps the old
    chaining words and the pointers in registers
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (block block_size block_word order_order)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Symbolic
open Wide (Frozen)

/-- The table has the mask for all lanes. -/
private theorem table_ready : setting.table.Ready := by
  change setting.table.mask = lanes capacity
  decide +kernel

/-- The names of the start are free. -/
private theorem table_opens : setting.table.opens 21 = true := by decide +kernel

private theorem ends_eq' : Sha1.roundsRun setting.table stateWords blockWords = .ok ends :=
  Reflect.eq_of_gives (by decide +kernel)

/-- The registers after the rounds. -/
noncomputable def restRegs : List Value := (List.range 32).map fun i => match i with
  | 0 => .addr 0 0
  | 2 => .addr 1 0
  | 5 => .addr 1 8
  | 6 | 7 | 8 | 9 => .word .loose (nth (.const 0) (i - 6) ends)
  | 10 => .addr 2 0
  | 11 => .addr 3 0
  | 12 => .addr 4 0
  | 13 => .addr 6 0
  | 14 => .word .loose (nth (.const 0) 4 ends)
  | 15 => .word .loose (.name 4)
  | 17 => .word .loose (.name 3)
  | 18 => .word .loose (.name 1)
  | 19 => .word .loose (.name 2)
  | 20 => .word .loose (.name 5)
  | 27 => .addr 5 0
  | _ => .top

/-- The state after the rounds. -/
noncomputable def rest : Snapshot where
  pc := 0x14d030
  regs := restRegs
  cells := []

private theorem last_rest : (last.pc.beq rest.pc && (List.range 32).all fun i =>
    (last.reg i).fits (rest.reg i)) = true := by decide +kernel

/-- The register of a chaining word. -/
def word (k : Nat) : Nat := if k = 4 then 14 else 6 + k

/-- The register that keeps an old chaining word. -/
def saved (k : Nat) : Nat := match k with
  | 0 => 18
  | 1 => 19
  | 2 => 17
  | 3 => 15
  | _ => 20

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word}

/-- The words and addresses before the rounds. -/
def assignment (r : Nat → Word) (m : Memory) : Assignment where
  free k := if k ≤ 5 then (r (word (k - 1))).truncate 32
    else (block (ShortHash.sha1.words (slice m (r 11) 64)) 0)[k - 6]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => r 2
    | 2 => r 10
    | 3 => r 11
    | 4 => r 12
    | 5 => r 27
    | _ => r 13
  origin := rfl

private theorem zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

private theorem name_word {k : Nat} (lt : k < 5) :
    (r (word k)).truncate 32 = (assignment r m).den setting.table (.name (k + 1)) := by
  rw [den_name table_opens (by decide) (by omega) (by omega)]
  change _ = ite _ _ _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

private theorem holds_word {v : Value} {k : Nat} {x : Word} (at_ : v = .word .loose (.name (k + 1)))
    (same : x = r (word k)) (lt : k < 5) : v.Holds setting.table (assignment r m) x := by
  subst at_ same
  exact name_word lt

private theorem word_holds {v : Value} {e : Reflect.Expr} {A : Assignment} {x : Word}
    (h : v.Holds setting.table A x) (at_ : v = .word .loose e) :
    x.truncate 32 = A.den setting.table e := by
  subst at_
  exact h

private theorem start_regs (slots : r 5 = r 2 + 8#64) :
    loopStart.Registers setting.table (assignment r m) r := by
  intro i
  match i with
  | 0 => exact zero 0
  | 2 => exact zero (r 2)
  | 5 => exact slots
  | 6 => exact holds_word (k := 0) rfl rfl (by decide)
  | 7 => exact holds_word (k := 1) rfl rfl (by decide)
  | 8 => exact holds_word (k := 2) rfl rfl (by decide)
  | 9 => exact holds_word (k := 3) rfl rfl (by decide)
  | 10 => exact zero (r 10)
  | 11 => exact zero (r 11)
  | 12 => exact zero (r 12)
  | 13 => exact zero (r 13)
  | 14 => exact holds_word (k := 4) rfl rfl (by decide)
  | 27 => exact zero (r 27)
  | 1 | 3 | 4 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 28 | 29 | 30 | 31 =>
    trivial
  | k + 32 =>
    change (nth .top (k + 32) loopRegs).Holds _ _ _
    rw [length_nth _ (by simp [loopRegs])]
    trivial

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem start_holds (slots : r 5 = r 2 + 8#64) :
    loopStart.Holds setting.table (assignment r m) setting.shapes ⟨0x14d058#64, r, m⟩ := by
  refine ⟨rfl, start_regs slots, fun i s at_ j inside => ?_⟩
  match i, at_ with
  | 0, at_ =>
    change (nth _ j (List.replicate 8 (Cell.whole .top))).Holds _ _ _
    rw [unknown_row]
    trivial
  | 1, at_ =>
    obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [setting, blockShapes] using at_
    rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, BitVec.add_zero]
    refine (pairs_holds (f := .reversed) (first := 6) (count := 8)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_reversed_name table_opens (by decide) (by omega) (by omega)]
    change _ = reverse (ite _ _ _)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, block_word _ _ _ (by omega)]
    exact (order_order .sha1 _).symm
  | i + 2, at_ => simp [setting, blockShapes] at at_

private theorem layout (frame : Owned p.readable p.writable 8 (r 2 + 8#64, 64))
    (chunk : Shown p.readable 1 (r 11, 64)) (fixed : Fixed p.writable (r 11, 64)) :
    Layout (assignment r m) p blockShapes := by
  have first : (Shape.mk 1 8 64 8 true).start (assignment r m) = r 2 + 8#64 := rfl
  have second : (Shape.mk 3 0 64 1 false).start (assignment r m) = r 11 := BitVec.add_zero _
  constructor
  · intro j s at_
    match j, at_ with
    | 0, at_ =>
      cases at_
      exact ⟨first ▸ frame.read, fun _ => first ▸ frame.write, first ▸ frame.aligned⟩
    | 1, at_ =>
      cases at_
      exact ⟨second.symm ▸ chunk.read, (fun h => nomatch h), Nat.mod_one _⟩
    | j + 2, at_ => simp [blockShapes] at at_
  · intro j k s u at_ at' ne writable
    match j, at_ with
    | 0, at_ =>
      cases at_
      match k, at' with
      | 0, _ => exact absurd rfl ne
      | 1, at' =>
        cases at'
        rw [first, second]
        exact (apart_fixed fixed frame.write .refl .refl).reads
      | k + 2, at' => simp [blockShapes] at at'
    | 1, at_ =>
      cases at_
      contradiction
    | j + 2, at_ => simp [blockShapes] at at_

/-- The rounds of one block. -/
theorem leads_rounds (code : blockCode.Loaded p m)
    (frame : Owned p.readable p.writable 8 (r 2 + 8#64, 64))
    (chunk : Shown p.readable 1 (r 11, 64)) (fixed : Fixed p.writable (r 11, 64))
    (slots : r 5 = r 2 + 8#64) {s : Array UInt32} (size : s.size = 5)
    (words : ∀ k < 5, (r (word k)).truncate 32 = s[k]!.toBitVec) :
    Wide.Leads p lib ⟨0x14d058#64, r, m⟩ fun w => w.pc = 0x14d030#64 ∧ Frozen p m w.mem ∧
      (∀ k ∈ [2, 5, 10, 11, 12, 13, 27], w.regs k = r k) ∧
      ∀ k < 5, (ShortHash.sha1.rounds s (slice m (r 11) 64))[k]!.toBitVec =
        (w.regs (saved k)).truncate 32 + (w.regs (word k)).truncate 32 := by
  have fits : setting.WideFits (assignment r m) p m :=
    ⟨table_ready, layout frame chunk fixed, code⟩
  refine (last.leads _ _ lib _ fits (start_holds slots)).mono fun w ⟨held, keep⟩ => ?_
  have same := Bool.and_eq_true_iff.mp last_rest
  have regs (i : Nat) (lt : i < 32) : (rest.reg i).Holds setting.table (assignment r m)
      (Btcd.RiscV.reg w.regs i) :=
    Value.fits_holds (List.all_eq_true.mp same.2 i (List.mem_range.mpr lt)) (held.regs i)
  refine ⟨held.pc.trans (by rw [Nat.eq_of_beq_eq_true same.1]; rfl), keep, ?_, fun k lt => ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(regs 2 (by decide)).trans (zero _).symm, (regs 5 (by decide)).trans slots.symm,
      (regs 10 (by decide)).trans (zero _).symm, (regs 11 (by decide)).trans (zero _).symm,
      (regs 12 (by decide)).trans (zero _).symm, (regs 13 (by decide)).trans (zero _).symm,
      (regs 27 (by decide)).trans (zero _).symm⟩
  · have hs : Words setting.table (assignment r m) s stateWords := by
      refine names_words table_opens (by decide) (by decide) (by decide) size fun k lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, words k lt]
    have hb : Words setting.table (assignment r m)
        (block (ShortHash.sha1.words (slice m (r 11) 64)) 0) blockWords := by
      refine names_words table_opens (by decide) (by decide) (by decide) (block_size _ _)
        fun k lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have old {j : Nat} (small : j < 5) : (assignment r m).den setting.table (.name (j + 1)) =
        s[j]!.toBitVec := by rw [← name_word small, words j small]
    rw [Core.ShortHash.rounds_one]
    refine (Reflect.Sha1.rounds_run table_ready hs hb ends_eq' k lt).trans ?_
    match k, lt with
    | 0, _ =>
      exact congrArg₂ (· + ·)
        ((word_holds (regs 18 (by decide)) rfl).trans (old (j := 0) (by decide))).symm
        (word_holds (regs 6 (by decide)) rfl).symm
    | 1, _ =>
      exact congrArg₂ (· + ·)
        ((word_holds (regs 19 (by decide)) rfl).trans (old (j := 1) (by decide))).symm
        (word_holds (regs 7 (by decide)) rfl).symm
    | 2, _ =>
      exact congrArg₂ (· + ·)
        ((word_holds (regs 17 (by decide)) rfl).trans (old (j := 2) (by decide))).symm
        (word_holds (regs 8 (by decide)) rfl).symm
    | 3, _ =>
      exact congrArg₂ (· + ·)
        ((word_holds (regs 15 (by decide)) rfl).trans (old (j := 3) (by decide))).symm
        (word_holds (regs 9 (by decide)) rfl).symm
    | 4, _ =>
      exact congrArg₂ (· + ·)
        ((word_holds (regs 20 (by decide)) rfl).trans (old (j := 4) (by decide))).symm
        (word_holds (regs 14 (by decide)) rfl).symm

/-- The rounds of one block for a caller that knows the ranges of the memory. -/
theorem leads_pass (code : blockCode.Loaded p m)
    (frame : Owned p.readable p.writable 8 (r 2 + 8#64, 64))
    (chunk : Shown p.readable 1 (r 11, 64)) (gap : Apart (r 2 + 8#64, 64) (r 11, 64))
    (slots : r 5 = r 2 + 8#64) {s : Array UInt32} (size : s.size = 5)
    (words : ∀ k < 5, (r (word k)).truncate 32 = s[k]!.toBitVec) :
    Wide.Leads p lib ⟨0x14d058#64, r, m⟩ fun w => w.pc = 0x14d030#64 ∧
      Changes [(r 2 + 8#64, 64)] m w.mem ∧
      (∀ k ∈ [2, 5, 10, 11, 12, 13, 27], w.regs k = r k) ∧
      ∀ k < 5, (ShortHash.sha1.rounds s (slice m (r 11) 64))[k]!.toBitVec =
        (w.regs (saved k)).truncate 32 + (w.regs (word k)).truncate 32 := by
  let part (x : Word) : Prop := ¬Outside [(r 2 + 8#64, 64)] x
  have rounds := leads_rounds (p := p.limit part) (lib := lib) ⟨code.mapped, code.executable⟩
    ⟨frame.toShown, frame.write.1, fun i lt => ⟨frame.write.2 i lt, fun out =>
      outside_iff.mp out _ (.head _) (hits_offset lt)⟩⟩ chunk
    (fun x hit can => can.2 (outside_iff.mpr
      (List.forall_mem_singleton.mpr fun own => gap x own hit))) slots size words
  exact rounds.unlimited.mono fun w ⟨pc, keep, rest⟩ =>
    ⟨pc, fun x out => keep x fun can => can.2 out, rest⟩

end BtcLean.Impl.ISA.RV64.GoSha1
