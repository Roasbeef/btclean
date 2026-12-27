import BtcLean.Impl.ISA.Reflect.Reverse
import BtcLean.Impl.ISA.X86.Reflect.Arithmetic
import BtcLean.Impl.ISA.X86.Reflect.Save

/-!
  # Symbolic execution of one x86-64 instruction

  The program counter of the description is the address of the next
  instruction, as in the machine.

  Checked claims:
  * If the symbolic step succeeds, the instruction has permission for its
    memory accesses, and the new description fits the new machine state.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (Alu Turn Lanes reads writes user location low)

/-- Both operands name the same register. -/
def twins : Operand → Operand → Bool
  | .reg i, .reg j => i.beq j
  | _, _ => false

/-- An operation with two operands. -/
def aluStep (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (d a : Operand)
    (op : Alu) : Result Snapshot := match Nat.ble n 64 && !carries op with
  | true => (look t shapes s n d).bind fun x => (look t shapes s n a).bind fun y =>
      (arith t n (twins d a) x.load y.load op).bind fun r => match op with
        | .cmp => .ok (s.mark r.2)
        | _ => save t shapes (s.mark r.2) n d (.whole r.1)
  | false => .fail 33

/-- Add one or subtract one. -/
def countStep (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (d : Operand)
    (up : Bool) : Result Snapshot := (look t shapes s n d).bind fun x =>
  match Nat.ble n 64, number n x.load with
  | true, some i =>
    let r : BitVec n := match up with
      | true => BitVec.ofNat n i + 1
      | false => BitVec.ofNat n i - 1
    save t shapes (s.mark (.zero (r == 0))) n d (.whole (.addr 0 r.toNat))
  | true, none =>
    (symbolic t n x.load (.addr 0 1) (match up with | true => .add | false => .sub)).bind fun v =>
      save t shapes (s.mark .none) n d (.whole v)
  | false, _ => .fail 33

/-- The number of places of a shift. -/
def places (s : Snapshot) (n : Nat) : Option Nat → Option Nat
  | some k => some k
  | none => match number 64 (s.val 1) with
    | some k => some (k % match n with | 64 => 64 | _ => 32)
    | none => none

/-- Put a cell on the stack. -/
def pushStep (t : Table) (shapes : List Shape) (s : Snapshot) (c : Cell) : Result Snapshot :=
  (Value.plus t (s.val 4) (.addr 0 0xfffffffffffffff8)).bind fun v =>
    (poke t shapes s 64 v c).bind fun s => .ok (s.put 4 (.whole v))

/-- Take a cell from the stack. -/
def popStep (t : Table) (shapes : List Shape) (s : Snapshot)
    (k : Snapshot → Cell → Result Snapshot) : Result Snapshot :=
  (peek t shapes s 64 (s.val 4)).bind fun c =>
    (Value.plus t (s.val 4) (.addr 0 8)).bind fun v => k (s.put 4 (.whole v)) c

/-- The halves of a vector operand. -/
def pairOf (t : Table) (shapes : List Shape) (s : Snapshot) : Operand → Result (Cell × Cell)
  | .reg i => .ok (s.reg (low i), s.reg (low i + 1))
  | .imm _ => .fail 34
  | a => (s.target t a).bind fun v => (Value.plus t v (.addr 0 8)).bind fun w =>
      (peek t shapes s 64 v).bind fun l => (peek t shapes s 64 w).bind fun h => .ok (l, h)

/-- Write both halves of a vector operand. -/
def setPair (t : Table) (shapes : List Shape) (s : Snapshot) (c : Cell × Cell) :
    Operand → Result Snapshot
  | .reg i => .ok ((s.put (low i) c.1).put (low i + 1) c.2)
  | .imm _ => .fail 34
  | a => (s.target t a).bind fun v => (Value.plus t v (.addr 0 8)).bind fun w =>
      (poke t shapes s 64 v c.1).bind fun s => poke t shapes s 64 w c.2

/-- An operation on the lanes of two vector registers. -/
def lanesOf (s : Snapshot) (i j : Nat) : Lanes → Result (Cell × Cell)
  | .xor => match i.beq j with
    | true => .ok (.whole (.addr 0 0), .whole (.addr 0 0))
    | false => .fail 35
  | .lowD => .ok (.pair ((s.reg (low i)).half false) ((s.reg (low j)).half false),
      .pair ((s.reg (low i)).half true) ((s.reg (low j)).half true))
  | .highD => .ok (.pair ((s.reg (low i + 1)).half false) ((s.reg (low j + 1)).half false),
      .pair ((s.reg (low i + 1)).half true) ((s.reg (low j + 1)).half true))
  | .lowQ => .ok (s.reg (low i), s.reg (low j))
  | .highQ => .ok (s.reg (low i + 1), s.reg (low j + 1))
  | _ => .fail 35

/-- Execute one instruction. -/
def step (t : Table) (shapes : List Shape) (op : Wide.Instruction) (s : Snapshot) :
    Result Snapshot := match op with
  | .nop => .ok s
  | .alu op n d a => aluStep t shapes s n d a op
  | .test n a b => (look t shapes s n a).bind fun x => (look t shapes s n b).bind fun y =>
      match Nat.ble n 64, number n x.load, number n y.load with
      | true, some i, some j =>
        .ok (s.mark (.of (Wide.logical (BitVec.ofNat n i &&& BitVec.ofNat n j))))
      | _, _, _ => .ok (s.mark .none)
  | .not n d => match n.beq 32 with
    | true => (look t shapes s 32 d).bind fun x =>
      (bits32 t Nat.xor x.load (.addr 0 Bits.ones)).bind fun v => save t shapes s 32 d (.whole v)
    | false => .fail 40
  | .inc n d => countStep t shapes s n d true
  | .dec n d => countStep t shapes s n d false
  | .mov n d a => (look t shapes s n a).bind (save t shapes s n d)
  | .extend false m n d a => match m.beq 8 && Nat.ble n 64 with
    | true => (look t shapes s 8 a).bind fun x =>
      (Value.turn t .zero 0 0xff x.load).bind fun v => save t shapes s n (.reg d) (.whole v)
    | false => .fail 40
  | .lea n d a => (s.target t a).bind fun v => save t shapes s n (.reg d) (.whole v)
  | .turn op n d k => match Nat.ble n 64, places s n k with
    | true, some k => (look t shapes s n d).bind fun x => (spin t n k x.load op).bind fun v =>
        save t shapes (s.mark .none) n d (.whole v)
    | _, _ => .fail 36
  | .bswap n d => match n.beq 32 with
    | true => (s.val d).expr.bind fun e => (t.toBits e).bind fun b =>
      save t shapes s 32 (.reg d) (.whole (.word .zero (.bits b.reversed)))
    | false => .fail 40
  | .push a => (look t shapes s 64 a).bind (pushStep t shapes s)
  | .pop d => popStep t shapes s fun s c => .ok (s.put d c)
  | .jcc cc d => match s.flags.test cc with
    | some true => .ok (s.goto ((s.pc + d.toNat) % 0x10000000000000000))
    | some false => .ok s
    | none => .fail 37
  | .jmp d => .ok (s.goto ((s.pc + d.toNat) % 0x10000000000000000))
  | .call d => (pushStep t shapes s (.whole (.addr 0 s.pc))).bind fun r =>
      .ok (r.goto ((s.pc + d.toNat) % 0x10000000000000000))
  | .ret => popStep t shapes s fun s c => match number 64 c.load with
    | some x => .ok (s.goto x)
    | none => .fail 38
  | .move false d a => (pairOf t shapes s a).bind fun c => setPair t shapes s c d
  | .move true (.reg d) (.reg a) =>
    setPair t shapes s (s.reg (low a), s.reg (low a + 1)) (.reg d)
  | .load n d a => (look t shapes s n a).bind fun c => match n with
    | 64 => setPair t shapes s (c, .whole (.addr 0 0)) (.reg d)
    | 32 => setPair t shapes s (.whole (cut c.load), .whole (.addr 0 0)) (.reg d)
    | _ => .fail 39
  | .store n d r => save t shapes s n d (s.reg (low r))
  | .lanes op d (.reg a) => (lanesOf s d a op).bind fun c => setPair t shapes s c (.reg d)
  | _ => .fail 12

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s s' : Snapshot}
  {u : State} {q : Place} {v : Value} {c : Cell} {x y : Word} {a d : Operand} {n k : Nat}
  {op : Alu} {c2 : Cell × Cell} {w2 : Word × Word}

private theorem twins_eq (h : twins d a = true) : content u n d = content u n a := by
  unfold twins at h
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · contradiction

private theorem mark_ok (held : s.Holds t A shapes u) :
    (s.mark .none).Holds t A shapes { u with flags := u.flags } :=
  Snapshot.mark_holds held trivial

private theorem alu_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (h : aluStep t shapes s n d a op = .ok s') :
    ((op = .cmp → Wide.Reaches (reads p) u (n / 8) d) ∧
      (op ≠ .cmp → Wide.Modifies p u (n / 8) d) ∧ Wide.Reaches (reads p) u (n / 8) a) ∧
      ∃ v, Wide.alu u n d (Wide.read u n d) (Wide.read u n a) op = some v ∧
        s'.Holds t A shapes v := by
  unfold aluStep at h
  split at h
  · rename_i fine
    rw [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at fine
    obtain ⟨cx, one, h⟩ := Result.of_bind h
    obtain ⟨cy, two, h⟩ := Result.of_bind h
    obtain ⟨⟨v, m⟩, three, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    obtain ⟨hy, ry, ey⟩ := look_holds ready layout held two
    obtain ⟨new, flags⟩ := arith_holds ready fine.1 three (Cell.load_holds hx)
      (Cell.load_holds hy) twins_eq
    rw [ex, ey]
    by_cases cmp : op = .cmp
    · subst cmp
      cases h
      exact ⟨⟨fun _ => rx, fun ne => absurd rfl ne, ry⟩, _, rfl,
        Snapshot.mark_holds held flags⟩
    · have kept : save t shapes (s.mark m) n d (.whole v) = .ok s' := by
        cases op <;> first | exact h | exact absurd rfl cmp
      obtain ⟨next, may, can⟩ := keep_holds
        (y := (result _ _ op).setWidth 64) ready layout
        (Snapshot.mark_holds held flags) (new cmp) kept
      refine ⟨⟨fun eq => absurd eq cmp, fun _ => ⟨may, can⟩, ry⟩, _, alu_run fine.2 cmp, ?_⟩
      rwa [BitVec.setWidth_setWidth_of_le _ fine.1, BitVec.setWidth_eq] at next
  · contradiction

private theorem one_word : (1 : Word).setWidth n = 1#n := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem count_holds {up : Bool} (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (h : countStep t shapes s n d up = .ok s') :
    Wide.Modifies p u (n / 8) d ∧
      s'.Holds t A shapes (match up with
        | true => Wide.finish u n d (Wide.read u n d + 1)
          (Wide.counted u.flags (Wide.read u n d + 1))
        | false => Wide.finish u n d (Wide.read u n d - 1)
          (Wide.counted u.flags (Wide.read u n d - 1))) := by
  obtain ⟨cx, one, h⟩ := Result.of_bind h
  obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
  have counted (r : BitVec n) (small : n ≤ 64) :
      (Marks.zero (r == 0)).Holds (Wide.counted u.flags r) := by
    unfold Wide.counted
    split
    · rfl
    · change some (r.setWidth 64 == 0) = _
      rw [Option.some.injEq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        have := congrArg (BitVec.setWidth n) h
        rwa [BitVec.setWidth_setWidth_of_le _ small, BitVec.setWidth_eq, BitVec.ofNat_eq_ofNat,
          BitVec.setWidth_ofNat_of_le small] at this
      · rintro rfl
        simp
  have back (r : BitVec n) (small : n ≤ 64) : (r.setWidth 64).setWidth n = r := by
    rw [BitVec.setWidth_setWidth_of_le _ small, BitVec.setWidth_eq]
  split at h
  · rename_i i small two
    have small := Nat.ble_eq.mp small
    rw [ex, number_holds two (Cell.load_holds hx) small]
    cases up
    · obtain ⟨next, may, can⟩ := keep_holds ready layout
        (Snapshot.mark_holds held (counted _ small)) (constant n _) h
      rw [back _ small] at next
      exact ⟨⟨may, can⟩, next⟩
    · obtain ⟨next, may, can⟩ := keep_holds ready layout
        (Snapshot.mark_holds held (counted _ small)) (constant n _) h
      rw [back _ small] at next
      exact ⟨⟨may, can⟩, next⟩
  · rename_i small _
    have small := Nat.ble_eq.mp small
    obtain ⟨v, sum, kept⟩ := Result.of_bind h
    rw [ex]
    have new := symbolic_holds ready sum (Cell.load_holds hx) (literal 1)
    rw [one_word] at new
    obtain ⟨next, may, can⟩ := keep_holds ready layout
      (Snapshot.mark_holds held (m := .none) (f := Wide.counted u.flags
        (result ((content u n d).setWidth n) 1#n (match up with | true => .add | false => .sub)))
        trivial) new kept
    rw [back _ small] at next
    refine ⟨⟨may, can⟩, ?_⟩
    cases up <;> exact next
  · contradiction

private theorem push_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (new : c.Holds t A x) (h : pushStep t shapes s c = .ok s') :
    Wide.Pushes p u ∧ s'.Holds t A shapes (Wide.pushed u x) := by
  obtain ⟨v, one, h⟩ := Result.of_bind h
  obtain ⟨r, two, h⟩ := Result.of_bind h
  cases h
  have top : v.Holds t A (u.regs 4 - 8) := by
    rw [BitVec.sub_eq_add_neg]
    exact Value.plus_holds ready one (Snapshot.val_holds held 4) (known (by decide))
  obtain ⟨next, _, can⟩ := poke_holds layout held top new two
  refine ⟨can, ?_⟩
  have := Snapshot.put_holds next (c := .whole v) top 4
  simpa [Wide.pushed] using this

private theorem pop_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) {k : Snapshot → Cell → Result Snapshot}
    (h : popStep t shapes s k = .ok s') :
    Span (reads p) (u.regs 4) 8 ∧ ∃ r c, k r c = .ok s' ∧
      c.Holds t A (readLE u.mem (u.regs 4) 8) ∧
      r.Holds t A shapes { u with regs := X86.put u.regs 4 (u.regs 4 + 8) } := by
  obtain ⟨c, one, h⟩ := Result.of_bind h
  obtain ⟨v, two, h⟩ := Result.of_bind h
  obtain ⟨fits, may⟩ := peek_holds layout held (Snapshot.val_holds held 4) one
  exact ⟨may, _, _, h, fits, Snapshot.put_holds held (c := .whole v)
    (Value.plus_holds ready two (Snapshot.val_holds held 4) (literal 8)) 4⟩

/-- Two spans of eight bytes. -/
private theorem join_span {permit : Word → Prop}
    (one : Span (fun x => Wide.Canonical x ∧ permit x) x 8)
    (two : Span (fun x => Wide.Canonical x ∧ permit x) (x + 8) 8) :
    Span (fun x => Wide.Canonical x ∧ permit x) x 16 := by
  have low : Wide.Canonical x := by simpa using (one.2 0 (by decide)).1
  have low : x.toNat < 2 ^ 47 := low
  refine ⟨by omega, fun i lt => ?_⟩
  by_cases small : i < 8
  · exact one.2 i small
  · have := two.2 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
      change BitVec.ofNat 64 8 + _ = _
      rw [← BitVec.ofNat_add]
      congr 1
      omega] at this

private theorem pair_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (h : pairOf t shapes s a = .ok c2) :
    Wide.Vector (reads p) u false a ∧ c2.1.Holds t A (Wide.halves u a).1 ∧
      c2.2.Holds t A (Wide.halves u a).2 := by
  unfold pairOf at h
  split at h
  · cases h
    exact ⟨trivial, held.regs _, held.regs _⟩
  · contradiction
  · obtain ⟨v, one, h⟩ := Result.of_bind h
    obtain ⟨w, two, h⟩ := Result.of_bind h
    obtain ⟨l, three, h⟩ := Result.of_bind h
    obtain ⟨r, four, h⟩ := Result.of_bind h
    cases h
    have at_ := target_holds ready held one
    obtain ⟨hl, rl⟩ := peek_holds layout held at_ three
    obtain ⟨hr, rr⟩ := peek_holds layout held (Value.plus_holds ready two at_ (literal 8)) four
    have span := join_span rl rr
    cases a with
    | reg i => contradiction
    | imm v => contradiction
    | rip d => exact ⟨span, hl, hr⟩
    | mem f b i k d => exact ⟨span, hl, hr⟩

private theorem set_reg {i : Nat} (held : s.Holds t A shapes u) (one : c2.1.Holds t A w2.1)
    (two : c2.2.Holds t A w2.2) :
    ((s.put (low i) c2.1).put (low i + 1) c2.2).Holds t A shapes
      { u with regs := Wide.putHalves u.regs i w2 } :=
  Snapshot.put_holds (Snapshot.put_holds held one (low i)) two (low i + 1)

private theorem set_pair (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (one : c2.1.Holds t A w2.1) (two : c2.2.Holds t A w2.2)
    (h : setPair t shapes s c2 d = .ok s') :
    Wide.Vector (writes p) u false d ∧ s'.Holds t A shapes (match d with
      | .reg i => { u with regs := Wide.putHalves u.regs i w2 }
      | _ => { u with
        mem := storeLE 8 (storeLE 8 u.mem (location u d) w2.1) (location u d + 8) w2.2 }) := by
  unfold setPair at h
  split at h
  · cases h
    exact ⟨trivial, set_reg held one two⟩
  · contradiction
  · obtain ⟨v, first, h⟩ := Result.of_bind h
    obtain ⟨w, second, h⟩ := Result.of_bind h
    obtain ⟨r, third, h⟩ := Result.of_bind h
    have at_ := target_holds ready held first
    obtain ⟨mid, _, cl⟩ := poke_holds layout held at_ one third
    obtain ⟨last, _, cr⟩ := poke_holds layout mid (Value.plus_holds ready second at_ (literal 8))
      two h
    have span := join_span cl cr
    simp only [BitVec.setWidth_eq] at last
    cases d with
    | reg i => contradiction
    | imm v => contradiction
    | rip d => exact ⟨span, last⟩
    | mem f b i k d => exact ⟨span, last⟩

private theorem lanes_pair {a b : BitVec 32} {l h : Half} (one : l.Holds t A a)
    (two : h.Holds t A b) : (Cell.pair l h).Holds t A (Wide.twin a b) := by
  have low : Cell.pick false (Wide.twin a b) = a := by
    simp only [Cell.pick, Wide.twin]
    bv_decide
  have high : Cell.pick true (Wide.twin a b) = b := by
    simp only [Cell.pick, Wide.twin]
    bv_decide
  exact ⟨low.symm ▸ one, high.symm ▸ two⟩

private theorem lanes_holds {op : Lanes} {i j : Nat} (held : s.Holds t A shapes u)
    (h : lanesOf s i j op = .ok c2) :
    c2.1.Holds t A (op.apply (Wide.halves u (.reg i)) (Wide.halves u (.reg j))).1 ∧
      c2.2.Holds t A (op.apply (Wide.halves u (.reg i)) (Wide.halves u (.reg j))).2 := by
  have half (k : Nat) (b : Bool) : ((s.reg k).half b).Holds t A (Cell.pick b (u.regs k)) :=
    Cell.half_holds (held.regs k) b
  unfold lanesOf at h
  split at h
  · split at h
    · rename_i same
      cases h
      rw [Nat.eq_of_beq_eq_true same]
      simp only [Lanes.apply, BitVec.xor_self]
      exact ⟨known (t := t) (by rfl), known (t := t) (by rfl)⟩
    · contradiction
  · cases h
    exact ⟨lanes_pair (half _ false) (half _ false), lanes_pair (half _ true) (half _ true)⟩
  · cases h
    exact ⟨lanes_pair (half _ false) (half _ false), lanes_pair (half _ true) (half _ true)⟩
  · cases h
    exact ⟨held.regs _, held.regs _⟩
  · cases h
    exact ⟨held.regs _, held.regs _⟩
  · contradiction

private theorem moved {d : Word} (held : s.Holds t A shapes u) :
    (s.goto ((s.pc + d.toNat) % 0x10000000000000000)).Holds t A shapes
      { u with pc := u.pc + d } := by
  refine Snapshot.goto_holds held ?_
  rw [held.pc]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem places_holds {o : Option Nat} (held : s.Holds t A shapes u)
    (h : places s n o = some k) : Wide.places u n o = k := by
  unfold places at h
  split at h
  · cases h
    rfl
  · split at h
    · rename_i i one
      cases h
      have at_ := number_whole one (Snapshot.val_holds held 1)
      have lt : (BitVec.ofNat 64 i).toNat % 64 = i % 64 := by
        rw [BitVec.toNat_ofNat]
        omega
      have lt' : (BitVec.ofNat 64 i).toNat % 32 = i % 32 := by
        rw [BitVec.toNat_ofNat]
        omega
      unfold Wide.places
      dsimp only
      rw [at_]
      split
      · split
        · exact lt
        · exact absurd ‹n = 64› ‹_›
      · split
        · exact absurd rfl ‹¬_›
        · exact lt'
    · contradiction

private theorem swapped (y : BitVec 32) : Wide.swap 32 y = reverse y := by
  have plain : ¬(32 : Nat) = 64 := by decide
  have bytes : Wide.swap32 y = reverse y := by
    unfold Wide.swap32 reverse
    bv_decide
  unfold Wide.swap
  rw [ite_eq_right plain, BitVec.setWidth_eq, BitVec.setWidth_eq, bytes]

private theorem unmarked (held : s.Holds t A shapes u) {f : Flags} :
    (s.mark .none).Holds t A shapes { u with flags := f } :=
  Snapshot.mark_holds held trivial

/-- A successful symbolic step describes the machine step. -/
theorem step_holds {op : Wide.Instruction} {len : Nat} (ready : t.Ready)
    (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes { u with pc := u.pc + BitVec.ofNat 64 len })
    (h : step t shapes op s = .ok s') :
    Wide.Allowed p len u op ∧ ∃ v, Wide.execute op len u = some v ∧ s'.Holds t A shapes v := by
  have back {n : Nat} (r : BitVec n) (small : n ≤ 64) : (r.setWidth 64).setWidth n = r := by
    rw [BitVec.setWidth_setWidth_of_le _ small, BitVec.setWidth_eq]
  cases op
  case nop =>
    cases h
    exact ⟨trivial, _, rfl, held⟩
  case alu op n d a =>
    obtain ⟨⟨r, m, ra⟩, rest⟩ := alu_holds ready layout held h
    refine ⟨⟨?_, ra⟩, rest⟩
    cases op <;> first | exact r rfl | exact m nofun
  case test n a b =>
    obtain ⟨x, one, h⟩ := Result.of_bind h
    obtain ⟨y, two, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    obtain ⟨hy, ry, ey⟩ := look_holds ready layout held two
    refine ⟨⟨rx, ry⟩, _, rfl, ?_⟩
    split at h
    · rename_i i j small three four
      cases h
      have small := Nat.ble_eq.mp small
      refine Snapshot.mark_holds held ?_
      rw [ex, ey, number_holds three (Cell.load_holds hx) small,
        number_holds four (Cell.load_holds hy) small]
      exact Marks.of_holds _
    · cases h
      exact unmarked held
  case not n d =>
    unfold step at h
    dsimp only at h
    split at h <;> try contradiction
    obtain rfl := Nat.eq_of_beq_eq_true ‹_›
    obtain ⟨x, one, h⟩ := Result.of_bind h
    obtain ⟨v, two, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    have new := bits32_holds .xor two (Cell.load_holds hx) (known (w := 0xffffffff) (by decide))
    obtain ⟨next, may, can⟩ := keep_holds ready layout held new h
    refine ⟨⟨may, can⟩, _, rfl, ?_⟩
    rw [back _ (by decide), ← ex, show (0xffffffff : Word).setWidth 32 = BitVec.allOnes 32 by
      decide, BitVec.xor_allOnes] at next
    exact next
  case inc n d =>
    have := count_holds (up := true) ready layout held h
    exact ⟨this.1, _, rfl, this.2⟩
  case dec n d =>
    have := count_holds (up := false) ready layout held h
    exact ⟨this.1, _, rfl, this.2⟩
  case mov n d a =>
    obtain ⟨x, one, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    obtain ⟨next, _, can⟩ := save_holds ready layout held hx h
    refine ⟨⟨rx, can⟩, _, rfl, ?_⟩
    rw [← ex] at next
    exact next
  case lea n d a =>
    obtain ⟨v, one, h⟩ := Result.of_bind h
    exact ⟨trivial, _, rfl, (keep_holds ready layout held (target_holds ready held one) h).1⟩
  case turn op n d k =>
    unfold step at h
    dsimp only at h
    split at h
    · rename_i i small count
      have small := Nat.ble_eq.mp small
      obtain ⟨x, one, h⟩ := Result.of_bind h
      obtain ⟨v, two, h⟩ := Result.of_bind h
      obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
      have new := spin_holds small two (Cell.load_holds hx)
      obtain ⟨f, run⟩ := turn_run (s := { u with pc := u.pc + BitVec.ofNat 64 len }) (d := d)
        (x := (content { u with pc := u.pc + BitVec.ofNat 64 len } n d).setWidth n) two
      obtain ⟨next, may, can⟩ := keep_holds ready layout (unmarked held (f := f)) new h
      rw [back _ small] at next
      rw [← ex] at next run
      rw [← places_holds held count] at next run
      exact ⟨⟨may, can⟩, _, run, next⟩
    · contradiction
  case push a =>
    obtain ⟨x, one, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    obtain ⟨can, next⟩ := push_holds ready layout held hx h
    refine ⟨⟨rx, can⟩, _, rfl, ?_⟩
    rw [ex, BitVec.setWidth_eq]
    exact next
  case pop d =>
    obtain ⟨may, r, c, done, hc, hr⟩ := pop_holds (k := fun s c => .ok (s.put d c))
      ready layout held h
    cases done
    refine ⟨may, _, rfl, ?_⟩
    exact Snapshot.put_holds hr hc d
  case jcc cc d =>
    unfold step at h
    dsimp only at h
    split at h
    · cases h
      have := Marks.test_holds held.flags ‹_›
      refine ⟨trivial, _, congrArg (Option.map _) this, ?_⟩
      exact moved held
    · cases h
      have := Marks.test_holds held.flags ‹_›
      exact ⟨trivial, _, congrArg (Option.map _) this, held⟩
    · contradiction
  case jmp d =>
    cases h
    exact ⟨trivial, _, rfl, moved held⟩
  case call d =>
    obtain ⟨r, one, h⟩ := Result.of_bind h
    cases h
    have link : Cell.Holds t A _ (.whole (.addr 0 s.pc)) := known (t := t) held.pc
    obtain ⟨can, next⟩ := push_holds ready layout held link one
    refine ⟨can, _, rfl, Snapshot.goto_holds next ?_⟩
    rw [show u.pc + BitVec.ofNat 64 len = BitVec.ofNat 64 s.pc from held.pc]
    apply BitVec.eq_of_toNat_eq
    simp
  case ret =>
    obtain ⟨may, r, c, done, hc, hr⟩ := pop_holds (k := fun s c => match number 64 c.load with
      | some x => .ok (s.goto x)
      | none => .fail 38) ready layout held h
    split at done
    · rename_i x one
      cases done
      exact ⟨may, _, rfl, Snapshot.goto_holds hr (number_whole one (Cell.load_holds hc))⟩
    · contradiction
  case store n d r =>
    obtain ⟨next, _, can⟩ := save_holds ready layout held (held.regs (low r)) h
    exact ⟨can, _, rfl, next⟩
  case extend sign m n d a =>
    cases sign
    · unfold step at h
      dsimp only at h
      split at h <;> try contradiction
      have sizes := ‹(m.beq 8 && Nat.ble n 64) = true›
      rw [Bool.and_eq_true, Nat.ble_eq] at sizes
      obtain ⟨same, small⟩ := sizes
      obtain rfl := Nat.eq_of_beq_eq_true same
      obtain ⟨x, one, h⟩ := Result.of_bind h
      obtain ⟨v, two, h⟩ := Result.of_bind h
      obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
      have new := Value.turn_holds two (Cell.load_holds hx) (w := ((content { u with
        pc := u.pc + BitVec.ofNat 64 len } 8 a).setWidth 8).setWidth 64) fun _ => by
          generalize content _ 8 a = y
          rw [Mode.Holds]
          bv_decide
      obtain ⟨next, _, _⟩ := keep_holds ready layout held new h
      refine ⟨rx, _, rfl, ?_⟩
      rw [← ex, BitVec.setWidth_setWidth_of_le _ small] at next
      exact next
    · contradiction
  case bswap n d =>
    unfold step at h
    dsimp only at h
    split at h <;> try contradiction
    obtain rfl := Nat.eq_of_beq_eq_true ‹_›
    obtain ⟨e, one, h⟩ := Result.of_bind h
    obtain ⟨b, two, h⟩ := Result.of_bind h
    have old := Value.expr_low one (Snapshot.val_holds held d)
    have new : (Value.word .zero (.bits b.reversed)).Holds t A
        ((reverse ((u.regs d).setWidth 32)).setWidth 64) := by
      rw [Value.Holds, Assignment.den, Expr.den, Bits.den_reversed, Table.toBits_den two]
      change _ = (reverse (A.den t e)).setWidth 64
      rw [← old]
    obtain ⟨next, _, _⟩ := keep_holds ready layout held new h
    refine ⟨trivial, _, rfl, ?_⟩
    rw [back _ (by decide), ← swapped] at next
    exact next
  case load n d a =>
    obtain ⟨x, one, h⟩ := Result.of_bind h
    obtain ⟨hx, rx, ex⟩ := look_holds ready layout held one
    refine ⟨rx, _, rfl, ?_⟩
    have zero : Cell.Holds t A 0 (.whole (.addr 0 0)) := known (t := t) (by rfl)
    rw [ex]
    split at h
    · cases h
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact set_reg (w2 := (_, _)) held hx zero
    · cases h
      exact set_reg (c2 := (.whole _, _)) (w2 := (_, _)) held (cut_holds (Cell.load_holds hx)) zero
    · contradiction
  case move aligned d a =>
    cases aligned
    · obtain ⟨c, one, h⟩ := Result.of_bind h
      obtain ⟨may, hl, hr⟩ := pair_holds ready layout held one
      obtain ⟨can, next⟩ := set_pair ready layout held hl hr h
      refine ⟨⟨may, can⟩, ?_⟩
      cases d with
      | reg i => exact ⟨_, rfl, next⟩
      | imm v => contradiction
      | rip d => exact ⟨_, rfl, next⟩
      | mem f b i k d => exact ⟨_, rfl, next⟩
    · cases d <;> cases a <;> try contradiction
      cases h
      exact ⟨⟨trivial, trivial⟩, _, rfl,
        set_reg (c2 := (_, _)) (w2 := (_, _)) held (held.regs _) (held.regs _)⟩
  case lanes op d a =>
    cases a <;> try contradiction
    obtain ⟨c, one, h⟩ := Result.of_bind h
    cases h
    obtain ⟨hl, hr⟩ := lanes_holds held one
    exact ⟨trivial, _, rfl, set_reg held hl hr⟩
  all_goals contradiction

end BtcLean.Impl.ISA.X86.Reflect
