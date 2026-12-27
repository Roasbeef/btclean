import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockData
import BtcLean.Impl.ISA.RV64.Reflect.WideStretch
import BtcLean.Impl.ISA.RV64.WideLimit
import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # The rounds of btcd's RIPEMD-160 block function on RV64

  Checked claims:

  * from any state before the rounds of a block, the function replaces the
    chaining words by the result of the compression function in `BtcLean/Crypto`
  * it writes to no other bytes, and it keeps the pointers in registers
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_get)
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

private theorem news_eq : Ripemd160.compressRun setting.table stateWords blockWords = .ok news :=
  Reflect.eq_of_gives (by decide +kernel)

/-- The registers that keep their values. -/
def kept : List (Nat × Value) := [(2, .addr 1 0), (5, .addr 1 8), (6, .addr 6 0), (10, .addr 2 0),
  (11, .addr 3 0), (12, .addr 4 0), (13, .addr 7 0), (27, .addr 5 0)]

private theorem last_kept : (last.pc.beq 0x2b3dde &&
    kept.all fun k => (last.reg k.1).fits k.2) = true := by decide +kernel

private theorem last_state : Cells.fitsRow (nth [] 1 last.cells)
    (five (fun i => nth (.const 0) i news) 0) = true := by decide +kernel

/-- The register of a chaining word. -/
def word (k : Nat) : Nat := if k < 3 then 7 + k else 11 + k

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {b : Array UInt32}

/-- The words and addresses before the rounds. -/
def assignment (r : Nat → Word) (m : Memory) (b : Array UInt32) : Assignment where
  free k := if k ≤ 5 then (chaining m (r 10))[k - 1]!.toBitVec else b[k - 6]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => r 2
    | 2 => r 10
    | 3 => r 11
    | 4 => r 12
    | 5 => r 27
    | 6 => r 6
    | _ => r 13
  origin := rfl

private theorem zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

/-- What the caller knows before the rounds of a block. -/
structure Ready (p : Permissions) (m : Memory) (r : Nat → Word) (b : Array UInt32) : Prop where
  /-- The code and the tables. -/
  data : BlockData p m
  /-- The words of the block can be read. -/
  frame : Shown p.readable 8 (r 2 + 8#64, 64)
  /-- The chaining words can be written. -/
  state : Owned p.readable p.writable 8 (r 10, 20)
  /-- They are not in the frame. -/
  gap : Apart (r 10, 20) (r 2 + 8#64, 64)
  /-- The address of the words. -/
  slots : r 5 = r 2 + 8#64
  /-- The number of words. -/
  limit : r 18 = 16#64
  /-- The chaining words are in registers. -/
  words : ∀ k < 5, (r (word k)).truncate 32 = (chaining m (r 10))[k]!.toBitVec
  /-- The block has sixteen words. -/
  size : b.size = 16
  /-- They are in the frame. -/
  block : ∀ k < 16, (readLE m (r 2 + 8#64 + BitVec.ofNat 64 (4 * k)) 4).truncate 32 =
    b[k]!.toBitVec

private theorem name_word {k : Nat} (lt : k < 5) :
    (chaining m (r 10))[k]!.toBitVec = (assignment r m b).den setting.table (.name (k + 1)) := by
  rw [den_name table_opens (by decide) (by omega) (by omega)]
  change _ = ite _ _ _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

private theorem holds_word (ready : Ready p m r b) {v : Value} {k : Nat} {x : Word}
    (at_ : v = .word .loose (.name (k + 1))) (same : x = r (word k)) (lt : k < 5) :
    v.Holds setting.table (assignment r m b) x := by
  subst at_ same
  exact (ready.words k lt).trans (name_word lt)

private theorem start_regs (ready : Ready p m r b) :
    loopStart.Registers setting.table (assignment r m b) r := by
  intro i
  match i with
  | 0 => exact zero 0
  | 2 => exact zero (r 2)
  | 5 => exact ready.slots
  | 6 => exact zero (r 6)
  | 7 => exact holds_word ready (k := 0) rfl rfl (by decide)
  | 8 => exact holds_word ready (k := 1) rfl rfl (by decide)
  | 9 => exact holds_word ready (k := 2) rfl rfl (by decide)
  | 10 => exact zero (r 10)
  | 11 => exact zero (r 11)
  | 12 => exact zero (r 12)
  | 13 => exact zero (r 13)
  | 14 => exact holds_word ready (k := 3) rfl rfl (by decide)
  | 15 => exact holds_word ready (k := 4) rfl rfl (by decide)
  | 18 => exact ready.limit.trans (BitVec.zero_add _).symm
  | 27 => exact zero (r 27)
  | 1 | 3 | 4 | 16 | 17 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 28 | 29 | 30 | 31 => trivial
  | k + 32 =>
    change (nth .top (k + 32) loopRegs).Holds _ _ _
    rw [length_nth _ (by simp [loopRegs])]
    trivial

private theorem table_row {t : Table} {A : Assignment} {k : Nat} {x : Word} {l : List Nat}
    (origin : A.base 0 = 0) (lt : k < l.length) (value : x = BitVec.ofNat 64 (nth 0 k l)) :
    (nth Cells.unknown k (l.map fun k => Cell.whole (.addr 0 k))).Holds t A x := by
  induction l generalizing k with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons e l ih =>
    cases k with
    | zero =>
      change x = A.base 0 + BitVec.ofNat 64 e
      rw [origin]
      exact value.trans (BitVec.zero_add _).symm
    | succ k => exact ih (by simpa using lt) value

private theorem start_holds (ready : Ready p m r b) :
    loopStart.Holds setting.table (assignment r m b) setting.shapes ⟨2834044#64, r, m⟩ := by
  refine ⟨rfl, start_regs ready, fun i s at_ j inside => ?_⟩
  match i, at_ with
  | 0, at_ =>
    obtain rfl : Shape.mk 1 8 64 8 false = s := by simpa [setting, blockShapes] using at_
    have base : (Shape.mk 1 8 64 8 false).start (assignment r m b) = r 2 + 8#64 := rfl
    rw [Shape.read_view (by simp at inside ⊢; omega), base]
    refine (pairs_holds (f := .name) (first := 6) (count := 8)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_name table_opens (by decide) (by omega) (by omega), ready.block k (by omega)]
    change _ = ite _ _ _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  | 1, at_ =>
    obtain rfl : Shape.mk 2 0 20 8 true = s := by simpa [setting, blockShapes] using at_
    have row := (five_holds (t := setting.table) (A := assignment r m b)
      (m := (Shape.mk 2 0 20 8 true).view (assignment r m b) m) (a := 0#64)
      (f := .name) (first := 1)).mpr (fun k small => ?_) j (by simp at inside; omega)
    · rwa [BitVec.zero_add] at row
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.add_comm 1 k,
      ← name_word small, chaining_get _ _ small]
    exact congrArg (fun a => (readLE m (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _)
  | 2, at_ =>
    obtain rfl : Shape.mk 0 tablesBase 2560 8 false = s := by
      simpa [setting, blockShapes] using at_
    have base : (Shape.mk 0 tablesBase 2560 8 false).start (assignment r m b) = tables.1 :=
      BitVec.zero_add _
    have lt : j < 320 := by simp at inside; omega
    have size : tableEntries.length = 320 := by decide +kernel
    rw [Shape.read_view (by simp; omega), base]
    exact table_row (l := tableEntries) rfl (size ▸ lt) (ready.data.tableValue j lt)
  | i + 3, at_ => simp [setting, blockShapes] at at_

private theorem layout (ready : Ready p m r b) : Layout (assignment r m b) p blockShapes := by
  have zero : (Shape.mk 1 8 64 8 false).start (assignment r m b) = r 2 + 8#64 := rfl
  have one : (Shape.mk 2 0 20 8 true).start (assignment r m b) = r 10 := BitVec.add_zero _
  have two : (Shape.mk 0 tablesBase 2560 8 false).start (assignment r m b) = tables.1 :=
    BitVec.zero_add _
  constructor
  · intro j s at_
    match j, at_ with
    | 0, at_ =>
      cases at_
      exact ⟨zero.symm ▸ ready.frame.read, (fun h => nomatch h), zero.symm ▸ ready.frame.aligned⟩
    | 1, at_ =>
      cases at_
      exact ⟨one.symm ▸ ready.state.read, fun _ => one.symm ▸ ready.state.write,
        one.symm ▸ ready.state.aligned⟩
    | 2, at_ =>
      cases at_
      exact ⟨two.symm ▸ ready.data.table.read, (fun h => nomatch h),
        two.symm ▸ ready.data.table.aligned⟩
    | j + 3, at_ => simp [blockShapes] at at_
  · intro j k s u at_ at' ne writable
    match j, at_ with
    | 0, at_ =>
      cases at_
      contradiction
    | 1, at_ =>
      cases at_
      match k, at' with
      | 0, at' =>
        cases at'
        rw [zero, one]
        exact ready.gap.reads
      | 1, _ => exact absurd rfl ne
      | 2, at' =>
        cases at'
        rw [one, two]
        exact (apart_fixed ready.data.tableFixed ready.state.write .refl .refl).reads
      | k + 3, at' => simp [blockShapes] at at'
    | 2, at_ =>
      cases at_
      contradiction
    | j + 3, at_ => simp [blockShapes] at at_

private theorem new_words (ready : Ready p m r b) : Words setting.table (assignment r m b)
    (ShortHash.ripemd160.compress (chaining m (r 10)) b) news := by
  refine Ripemd160.compress_run table_ready ?_ ?_ news_eq
  · refine names_words table_opens (by decide) (by decide) (by decide) (by simp [chaining])
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · refine names_words table_opens (by decide) (by decide) (by decide) ready.size fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The rounds of one block. -/
theorem leads_rounds (ready : Ready p m r b) :
    Wide.Leads p lib ⟨2834044#64, r, m⟩ fun w => w.pc = 2833886#64 ∧ Frozen p m w.mem ∧
      (∀ k ∈ [2, 5, 6, 10, 11, 12, 13, 27], w.regs k = r k) ∧
      chaining w.mem (r 10) = ShortHash.ripemd160.compress (chaining m (r 10)) b := by
  have fits : setting.WideFits (assignment r m b) p m :=
    ⟨table_ready, layout ready, ready.data.code⟩
  refine (last.leads _ _ lib _ fits (start_holds ready)).mono fun w ⟨held, keep⟩ => ?_
  have same := Bool.and_eq_true_iff.mp last_kept
  have regs {k : Nat × Value} (mem : k ∈ kept) : k.2.Holds setting.table (assignment r m b)
      (Btcd.RiscV.reg w.regs k.1) :=
    Value.fits_holds (List.all_eq_true.mp same.2 k mem) (held.regs k.1)
  refine ⟨held.pc.trans (by rw [Nat.eq_of_beq_eq_true same.1]), keep, ?_, ?_⟩
  · have same (j b' o : Nat) (mem : (j, Value.addr b' o) ∈ kept) :
        Btcd.RiscV.reg w.regs j = (assignment r m b).base b' + BitVec.ofNat 64 o := regs mem
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(same 2 1 0 (by simp [kept])).trans (zero _).symm,
      (same 5 1 8 (by simp [kept])).trans ready.slots.symm,
      (same 6 6 0 (by simp [kept])).trans (zero _).symm,
      (same 10 2 0 (by simp [kept])).trans (zero _).symm,
      (same 11 3 0 (by simp [kept])).trans (zero _).symm,
      (same 12 4 0 (by simp [kept])).trans (zero _).symm,
      (same 13 7 0 (by simp [kept])).trans (zero _).symm,
      (same 27 5 0 (by simp [kept])).trans (zero _).symm⟩
  · have row : ∀ j < 3, (nth Cells.unknown j
        (five (fun i => nth (.const 0) i news) 0)).Holds setting.table (assignment r m b)
          (readLE ((Shape.mk 2 0 20 8 true).view (assignment r m b) w.mem)
            (0#64 + BitVec.ofNat 64 (8 * j)) 8) := by
      intro j lt
      rw [BitVec.zero_add]
      exact Cells.fitsRow_holds last_state j
        (held.cells 1 ⟨2, 0, 20, 8, true⟩ rfl j (by simp; omega))
    have words := new_words ready
    have size : (ShortHash.ripemd160.compress (chaining m (r 10)) b).size = 5 := rfl
    refine Array.ext (by rw [size]; simp [chaining]) fun k lt lt' => ?_
    have small : k < 5 := by simpa [chaining] using lt
    have word := five_holds.mp row k small
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.zero_add,
      words.den k, getElem!_pos (ShortHash.ripemd160.compress _ _) k lt'] at word
    simp only [chaining, Array.getElem_ofFn]
    refine (congrArg UInt32.ofBitVec (Eq.trans ?_ word))
    exact congrArg (fun a => (readLE w.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _).symm

/-- The rounds of one block write only to the chaining words. -/
theorem leads_pass (ready : Ready p m r b) :
    Wide.Leads p lib ⟨2834044#64, r, m⟩ fun w => w.pc = 2833886#64 ∧
      Changes [(r 10, 20)] m w.mem ∧
      (∀ k ∈ [2, 5, 6, 10, 11, 12, 13, 27], w.regs k = r k) ∧
      chaining w.mem (r 10) = ShortHash.ripemd160.compress (chaining m (r 10)) b := by
  let part (x : Word) : Prop := ¬Outside [(r 10, 20)] x
  have rounds := leads_rounds (p := p.limit part) (lib := lib) { ready with
    data := { ready.data with
      code := ⟨ready.data.code.mapped, ready.data.code.executable⟩
      tableFixed := fun x hit can => ready.data.tableFixed x hit can.1 }
    state := ⟨ready.state.toShown, ready.state.write.1, fun i lt => ⟨ready.state.write.2 i lt,
      fun out => outside_iff.mp out _ (.head _) (hits_offset lt)⟩⟩ }
  exact rounds.unlimited.mono fun w ⟨pc, keep, rest⟩ =>
    ⟨pc, fun x out => keep x fun can => can.2 out, rest⟩

end BtcLean.Impl.ISA.RV64.GoRipemd160
