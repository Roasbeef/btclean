import BtcLean.Impl.ISA.RV64.SetStackLong
import BtcLean.Impl.ISA.RV64.WitnessStartLongNeeds
import BtcLean.Impl.ISA.RV64.WitnessStartRelisted
import BtcLean.Impl.ISA.RV64.WitnessStartRestocked
import BtcLean.Impl.ISA.RV64.WitnessStartStacks

/-!
  # verifyWitnessProgram puts a long witness on the main stack on RV64

  Checked claims:
  * `Relisted.stacks_long`: the call of setStack replaces the main stack by the first items
    of the witness, however many they are. The table of the stack may move.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows headless)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Method.Refill (longWrites set_long)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

set_option maxRecDepth 32768

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {arr text main : Word} {e depth fee d rate cost capacity size rows : Nat}
  {rest front : List Item} {t : State} {m heap : Memory}

/-- A row of the header is an input or the depth, so the table does not meet the header. -/
theorem header_apart {G : Ground} {a : StackArea} (S : Stage G a m) :
    DisjointRead (G.vm + 288) 24 G.main (24 * G.rows) := by
  intro i lt
  refine Nat.le_of_not_lt fun inside => ?_
  obtain ⟨k, small, eq⟩ := Hits.offset (r := (G.vm + 288, 24)) inside
  have row : Hits (G.main, 24 * G.rows) (G.main + BitVec.ofNat 64 i) := hits_offset lt
  dsimp only at small eq
  rw [show G.main + BitVec.ofNat 64 i = G.vm + 288 + word k from eq.symm] at row
  by_cases low : k < 8
  · exact absurd row (Nat.not_lt.mpr (S.rows.apart _ (S.fixed.1.2 k low)))
  by_cases high : k < 16
  · have := S.apart i lt
    refine absurd (hits_offset (a := G.vm + 296) (n := 8) (i := k - 8) (by omega)) ?_
    rw [show G.vm + 296 + word (k - 8) = G.main + BitVec.ofNat 64 i by
      refine Eq.trans ?_ eq
      rw [show k = k - 8 + 8 by omega, word, word, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]
      bv_omega]
    exact Nat.not_lt.mpr this
  · have := S.fixed.2.2 (k - 16) (by omega)
    rw [show G.vm + 304 + BitVec.ofNat 64 (k - 16) = G.vm + 288 + word k by
      rw [show k = k - 16 + 16 by omega, word, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]
      bv_omega] at this
    exact absurd row (Nat.not_lt.mpr (S.rows.apart _ this))

/-- The inputs after the call of setStack, without the header of the main stack. -/
private abbrev Bare (A : Ask) (J : Word → Prop) : Word → Prop :=
  headless A.G.vm fun x => A.G.I x ∨ J x

/-- The first inputs without the header are some of them. -/
private theorem bare_inputs (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m) :
    ∀ x, headless A.G.vm A.G.I x → Bare A J x ∧ m x = A.G.start x :=
  fun x mem => ⟨⟨.inl mem.1, mem.2⟩, P.same x mem.1⟩

/-- The function may write the header and the table. -/
private theorem bare (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate) :
    GoFrame A.G.p A.G.H ⟨A.f, A.d, 432⟩ A.G.g (Bare A J) m m ∧
      GoOwned A.G.p A.G.H ⟨A.f, A.d, 32⟩ (Bare A J) (A.G.vm + 288) 24 m ∧
      GoOwned A.G.p A.G.H ⟨A.f, A.d, 32⟩ (Bare A J) A.G.main (24 * 1003) m := by
  have S := P.stage
  refine ⟨S.frame.fewer (fun _ => And.left) (L.guard.mono fun x s => (bare_inputs P x s).1),
    ?_, ?_⟩
  · have o := (L.header.callee H.stage.frame (k := 384) (d := A.d) (top := 32)
      (by dsimp only; omega) (by dsimp only; omega)).after P.spent.grown
    rw [show StackArea.callee ⟨A.f + word 384, 384 + A.d, 48⟩ 384 A.d 32 = ⟨A.f, A.d, 32⟩ from
      congrArg (fun b => (⟨b, A.d, 32⟩ : StackArea)) (BitVec.add_sub_cancel _ _)] at o
    exact { o with apart := fun x mem => Nat.not_lt.mp mem.2 }
  · have o := Loop.owned_fewer (S.rows.enter S.frame (d := A.d) (top := 32) le_rfl
      (show 32 ≤ 432 by decide)) (J := Bare A J) fun _ => And.left
    rw [← L.three]
    exact o

/-- The header and the table before the call. -/
private theorem table_before
    (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (L : LongNeeds A lib e depth fee d rate) :
    DisjointRead (A.G.vm + 288) 24 A.G.main (24 * 1003) ∧
      readLE m (A.G.vm + 288) 8 = A.G.main ∧ readLE m (A.G.vm + 304) 8 = word 1003 ∧
      readLE m (A.G.vm + 312) 1 = 0 := by
  rw [← L.three]
  exact ⟨header_apart (G := A.G.later J m) P.stage, P.stage.header⟩

/-- The addresses of the three words of the header. -/
private theorem header_words (vm : Word) :
    vm + 288 + 0 = vm + 288 ∧ vm + 288 + 8 = vm + 296 ∧ vm + 288 + 16 = vm + 304 :=
  ⟨BitVec.add_zero _, BitVec.add_assoc _ _ _, BitVec.add_assoc _ _ _⟩

/-- The run of setStack. -/
private theorem called
    (R : Relisted A q J cost rest.length script arr capacity text size t)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate)
    (even : verify + word q.done &&& ~~~1 = verify + word q.done)
    (items : A.items = front ++ rest) (few : rest.length < 2 ^ 28)
    (rich : A.G.H.charge 24 + 3 * rest.length * rate ≤ A.G.H.room t.mem) :
    Served A.G.p lib (fun u => (u.pc = verify + word q.done ∧ u.regs 2 = A.f ∧
        u.regs 27 = A.G.g) ∧
      (∃ table cap, Method.Refill.Filled A.G.p A.G.H (A.G.vm + 288) A.G.main A.wit rest.length t.mem
      table cap
        u.mem) ∧
      GoSpent A.G.H A.f (longWrites (A.G.vm + 288) A.G.main ++ [(A.f + 8, 24)])
        (A.G.H.charge 24 + 3 * rest.length * rate) t.mem u.mem) t := by
  have old := R.depth_kept H
  obtain ⟨k, low, now⟩ := H.before
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, ret, stack, thread, ⟨a10, a11, a12⟩, P, -, -⟩ := R
  dsimp only at pc ret stack thread a10 a11 a12 P old rich
  subst pc
  have deep := L.deep
  obtain ⟨thin, head, rows⟩ := bare P H L
  obtain ⟨apart, first, limit, -⟩ := table_before P L
  obtain ⟨-, at8, at16⟩ := header_words A.G.vm
  have inner := thin.enter (d := A.d) (top := 32) le_rfl (show 32 ≤ 432 by decide)
  have code := L.code _ m A.G.main A.G.rows (bare_inputs P)
  have needs := L.needs _ m (bare_inputs P)
  have W := L.witness.kept (bare_inputs P)
  rw [items] at W
  have W := W.below
  have enter : GoEnter A.G.p A.G.H A.d 32 btcdRV64SetStackBase btcdRV64SetStack (Bare A J) m
      ⟨btcdRV64SetStackBase, r, m⟩ := by
    refine ⟨rfl, code.redeem.refill.set.2.2, ?_, ?_⟩
    · dsimp only
      rw [ret]
      exact even
    · dsimp only
      rw [stack, thread]
      exact inner
  refine (set_long (old := k) (main := A.G.main) enter code.redeem.refill.set
    code.redeem.refill.drop needs needs.slices.quiet L.grows code.redeem.growJump
    code.redeem.growCode code.redeem.type L.price deep a10 a11 a12 ?_ ?_ W.lined ?_ (by omega) ?_
    (by omega) rich).mono fun u ⟨back, filled, spent⟩ => ?_
  · dsimp only
    rw [stack]
    exact {
      header := head
      words := ⟨first, at16 ▸ limit⟩
      table := rows
      lined := ⟨by have := P.stage.lined.1; change A.G.vm.toNat % 8 = 0 at this; bv_omega,
        P.stage.lined.2⟩
      place := .inr (.tail _ (.head _))
      apart := apart
      large := le_rfl }
  · dsimp only
    rw [stack]
    exact ⟨W.table.mono fun _ s => s.1, W.table.mono fun x s => inner.safe x s.2,
      W.table.mono fun x s => inner.off x s.2⟩
  · intro r mem i lt
    simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact head.apart _ (W.table.2 i lt).2
    · exact rows.apart _ (W.table.2 i lt).2
  · dsimp only
    rw [at8]
    exact old.trans now
  · dsimp only at spent
    rw [stack] at spent
    exact ⟨⟨back.1.trans ret, back.2.1.trans stack, back.2.2.trans thread⟩, filled, spent⟩

/-- The inputs lie outside of all that setStack changes. -/
private theorem bare_spare (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate) :
    ∀ x, Bare A J x → Outside (longWrites (A.G.vm + 288) A.G.main ++ [(A.f + 8, 24)]) x := by
  obtain ⟨thin, head, rows⟩ := bare P H L
  intro x mem r one
  simp only [longWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at one
  rcases one with rfl | rfl | rfl
  · exact head.apart x mem
  · exact rows.apart x mem
  · exact thin.spare (l := 8) (n := 24) (show 8 + 24 ≤ 432 by decide) x mem

/-- The stage of the function after setStack. -/
private theorem stage_after (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate) {n price : Nat}
    (few : n < 2 ^ 28)
    (F : Method.Refill.Filled A.G.p A.G.H (A.G.vm + 288) A.G.main A.wit n m main rows heap)
    (spent : GoSpent A.G.H A.f (longWrites (A.G.vm + 288) A.G.main ++ [(A.f + 8, 24)]) price m
      heap) :
    (∀ x, Bare A J x → heap x = m x) ∧
      Stage (A.moved J heap main rows).G ⟨A.f, A.d, 432⟩ heap := by
  have S := P.stage
  obtain ⟨thin, -, -⟩ := bare P H L
  obtain ⟨-, -, -, lax⟩ := table_before P L
  have spare := bare_spare P H L
  have keep : ∀ x, Bare A J x → heap x = m x :=
    fun x mem => spent.kept x (thin.safe x mem) (spare x mem)
  obtain ⟨h0, h1, h2⟩ := F.header
  obtain ⟨at0, at8, at16⟩ := header_words A.G.vm
  rw [at0] at h0
  rw [at16] at h2
  have room := F.room
  refine ⟨keep, {
    frame := ((spent.frame thin spare).rebase.protect (J := fun y => A.G.I y ∨ J y) S.frame.off
      fun x mem => (S.frame.safe x mem).grown spent.grown).fewer (fun _ => .inr)
        S.frame.guard.2.2
    lined := ⟨S.lined.1, F.lined⟩
    read := S.read
    fixed := S.fixed
    header := by
      refine ⟨h0, h2, (read_kept keep ?_).trans lax⟩
      have := S.fixed.2.field 8 1 (by decide)
      rw [show (A.G.later J m).vm + 304 + BitVec.ofNat 64 8 = A.G.vm + 312 from
        BitVec.add_assoc _ _ _] at this
      refine ⟨this.1, fun i lt => ⟨this.2 i lt, ?_⟩⟩
      obtain rfl : i = 0 := by omega
      intro hit
      have : (A.G.vm + 312 + BitVec.ofNat 64 0 - (A.G.vm + 288)).toNat < 24 := hit
      rw [show A.G.vm + 312 + BitVec.ofNat 64 0 - (A.G.vm + 288) = 24 by bv_omega] at this
      exact absurd this (by decide)
    wide := ⟨room.2.1, show rows < 2 ^ 31 by omega⟩
    depth := S.depth.after spent.grown
    rows := ?_
    apart := ?_ }⟩
  · rcases F.place with ⟨rfl, rfl⟩ | new
    · have o := S.rows.after spent.grown
      change GoOwned _ _ _ _ A.G.main (24 * A.G.rows) _ at o
      rwa [L.three] at o
    · exact new.owned S.frame
  · rcases F.place with ⟨rfl, rfl⟩ | new
    · have o := S.apart
      change DisjointRead (A.G.vm + 296) 8 A.G.main (24 * A.G.rows) at o
      rwa [L.three] at o
    · exact (S.depth.miss new.free).flip

/-- The change since the call of verifyWitnessProgram. -/
private theorem restocked (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate) {n price : Nat}
    (few : n < 2 ^ 28)
    (F : Method.Refill.Filled A.G.p A.G.H (A.G.vm + 288) A.G.main A.wit n m main rows heap)
    (spent : GoSpent A.G.H A.f (longWrites (A.G.vm + 288) A.G.main ++ [(A.f + 8, 24)]) price m
      heap) : Restocked A J (cost + price) main rows heap := by
  obtain ⟨keep, S⟩ := stage_after P H L few F spent
  obtain ⟨thin, -, -⟩ := bare P H L
  have three := L.three
  have room := F.room
  have head := S.header
  exact {
    spent := by
      refine (P.spent.wider (fun r mem => ?_) le_rfl).trans (Handler.rise thin (k := 0)
        (Nat.zero_le _) (by rw [show A.f - word 0 = A.f from BitVec.sub_zero _]; exact spent)
        fun r mem => ?_)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · exact .tail _ (.tail _ (List.mem_append_left _ mem))
      · simp only [longWrites, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact .inr (.tail _ (.head _))
        · refine .inr (.tail _ (.tail _ (List.mem_append_right _ ?_)))
          rw [← three]
          exact .tail _ (.head _)
        · exact .inl ⟨8, 24, rfl, by decide⟩
    same := fun x mem => (keep x (bare_inputs P x mem).1).trans (bare_inputs P x mem).2
    fresh := P.fresh
    live := fun x new => (S.frame.safe x (.inr new)).live
    header := ⟨head.1, head.2.1⟩
    place := F.place.imp (fun ⟨one, two⟩ => ⟨one, two.trans three.symm⟩) fun new =>
      ⟨new.read, new.write, fun i lt live => new.free i lt (P.spent.grown.live _ live), new.live⟩
    lined := F.lined
    apart := fun x new => Nat.not_lt.mpr (S.rows.apart x (.inr new))
    wide := ⟨room.2.1, by omega⟩ }

/-- The words of the frame after setStack. -/
private theorem words_after (P : Phase A.G J A.f A.d 384 32 A.own [] A.G.start cost A.words m)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate) {price : Nat}
    (spent : GoSpent A.G.H A.f (longWrites (A.G.vm + 288) A.G.main ++ [(A.f + 8, 24)]) price m
      heap) : FrameWords heap A.f A.words := by
  have S := P.stage
  refine P.words.call (a := ⟨A.f, A.d, 432⟩) (bare P H L).1 (n := 24)
    (rs := longWrites (A.G.vm + 288) A.G.main) (spent.wider (fun r mem => ?_) le_rfl) rfl
    ⟨show 432 ≤ 4096 by decide, by decide⟩ ?_
  · simp only [longWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl rfl
  · have zero : A.f + word 0 = A.f := BitVec.add_zero _
    have wide := H.stage.frame.callee (k := 384) (d := A.d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega) rfl
    have o := (L.header.callee H.stage.frame (k := 384) (d := A.d) (top := 432)
      (by dsimp only; omega) (by dsimp only; omega)).frame wide (off := 0) (l := 432) le_rfl
    rw [show StackArea.callee ⟨A.f + word 384, 384 + A.d, 48⟩ 384 A.d 432 = ⟨A.f, A.d, 432⟩ from
      congrArg (fun b => (⟨b, A.d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _), zero] at o
    have rows := S.rows.frame S.frame (off := 0) (l := 432) le_rfl
    change DisjointRead (A.f + word 0) 432 A.G.main (24 * A.G.rows) at rows
    rw [zero, L.three] at rows
    intro r mem
    simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact o.flip
    · exact rows.flip

/-- The rows after setStack. -/
private theorem rows_after {n : Nat}
    (F : Method.Refill.Filled A.G.p A.G.H (A.G.vm + 288) A.G.main A.wit n m main rows heap)
    (W : Rows m A.wit rest) (count : n = rest.length) : Rows heap main rest := by
  refine W.copied fun i lt x mem => ?_
  have part (o : Nat) (fits : o + 8 ≤ 24) :
      readLE heap (main + word (24 * i) + word o) 8 =
        readLE m (A.wit + word (24 * i) + word o) 8 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    refine Loop.read_moved fun k small => ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact F.copies (24 * i + o + k) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact part 0 (by decide)
  · exact part 8 (by decide)
  · exact part 16 (by decide)

/-- What the function needs for the rest of its run. -/
private theorem settled {price : Nat} (H : Seated A lib e depth fee)
    (L : LongNeeds A lib e depth fee d rate) (whole : Restocked A J price main rows heap) :
    Settled (A.moved J heap main rows) lib e depth fee where
  code := fun K out same => L.code (fun x => (A.G.I x ∨ J x) ∨ K x) out main rows fun x mem =>
    ⟨.inl (.inl mem.1), (same x (.inl mem.1)).trans (whole.same x mem)⟩
  deep := H.deep
  witness := L.witness.kept fun x mem => ⟨.inl mem.1, whole.same x mem⟩

/-- setStack puts the items on the main stack. -/
theorem Relisted.stacks_long
    (R : Relisted A q J cost rest.length script arr capacity text size t)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate)
    (even : verify + word q.done &&& ~~~1 = verify + word q.done)
    (items : A.items = front ++ rest) (few : rest.length < 2 ^ 28)
    (rich : A.G.H.charge 24 + 3 * rest.length * rate ≤ A.G.H.room t.mem) :
    Served A.G.p lib (fun u => ∃ main rows,
      Restocked A J (cost + (A.G.H.charge 24 + 3 * rest.length * rate)) main rows u.mem ∧
      (rest.length ≤ rows ∧ rows ≤ 1003 + 2 * rest.length) ∧
      (∀ x, headless A.G.vm (fun y => A.G.I y ∨ J y) x → u.mem x = t.mem x) ∧
      Settled (A.moved J u.mem main rows) lib e depth fee ∧
      Stocked (A.moved J u.mem main rows) (fun _ => False) 0 rest q.done u) t := by
  refine (called R H L even items few rich).mono
    fun u ⟨⟨pc, sp, g⟩, ⟨table, cap, F⟩, spent⟩ => ?_
  have P := R.phase
  obtain ⟨keep, S⟩ := stage_after P H L few F spent
  have whole := restocked P H L few F spent
  have W := L.witness.kept (bare_inputs P)
  rw [items] at W
  have P' : Phase (A.moved J u.mem table cap).G (fun _ => False) A.f A.d 384 32
      (A.moved J u.mem table cap).rs [] u.mem 0 A.words u.mem := {
    stage := S.later nofun nofun nofun
    words := words_after P H L spent
    spent := .refl
    owned := nofun
    old := nofun
    apart := ⟨.nil, nofun⟩
    fresh := nofun
    same := fun _ _ => rfl }
  exact ⟨table, cap, whole, ⟨F.room.1, F.room.2.2⟩, keep, settled H L whole, ⟨pc, sp, g, P'⟩,
    (header_words A.G.vm).2.1 ▸ F.header.2.1, rows_after F W.below.rows rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
