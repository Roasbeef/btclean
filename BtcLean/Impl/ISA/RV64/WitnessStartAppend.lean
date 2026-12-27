import BtcLean.Impl.ISA.RV64.WitnessStartChosen
import BtcLean.Impl.ISA.RV64.WitnessStartRelisted

/-!
  # verifyWitnessProgram adds the script to the list on RV64

  Checked claims:
  * `Chosen.lists`: after the parser every run comes to the call of setStack, and the
    list of the engine has the script as its last entry.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {arr text : Word} {e depth fee cost capacity size n : Nat} {m : Memory} {t : State}

/-- One of the copies of the code. -/
def Which (q : ListSite) : Prop := q = keySite ∨ q = hashSite ∨ ∃ n, q = tapSite n

/-- The blocks of the copy. -/
theorem Which.code (h : Which q) {p : Permissions}
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size) : ListCode p q := by
  rcases h with rfl | rfl | ⟨n, rfl⟩
  · exact keyList run
  · exact hashList run
  · exact tapList run n

/-- The slots of the script lie in the frame. -/
theorem Which.slots (h : Which q) : q.ptr + 8 ≤ 384 ∧ q.len + 8 ≤ 384 ∧ q.cap + 8 ≤ 384 ∧
    q.num + 8 ≤ 432 ∧ (∀ w ∈ q.more, w.1 + 8 ≤ 432) ∧
    verify + word q.parsed &&& ~~~1 = verify + word q.parsed ∧
    verify + word q.back &&& ~~~1 = verify + word q.back := by
  rcases h with rfl | rfl | ⟨n, rfl⟩
  · decide
  · decide
  · simp only [tapSite, List.mem_singleton, forall_eq]
    decide

/-- From the place where the list has room to the call of setStack. The row is at
`arr`. -/
theorem appends (H : Seated A lib e depth fee) (which : Which q)
    (P : Phase A.G J A.f A.d 384 32 A.own [(StackPush.slot arr A.count, 24), (A.G.vm + 128, 24)]
      A.G.start cost (A.chosen q script text size) m)
    (code : StartCode (A.G.later J m) lib e depth fee)
    (pc : t.pc = verify + word q.room) (stack : t.regs 2 = A.f) (thread : t.regs 27 = A.G.g)
    (regs : t.regs 5 = A.G.vm ∧ t.regs 10 = arr ∧ t.regs 11 = word (A.count + 1))
    (writes : Changes [(A.G.vm + 128, 24)] m t.mem)
    (first : readLE t.mem (A.G.vm + 128) 8 = arr)
    (last : readLE t.mem (A.G.vm + 144) 8 = word capacity)
    (fits : A.count + 1 ≤ capacity) (small : capacity < 2 ^ 31) (lined : arr.toNat % 8 = 0)
    (wide : arr.toNat + 24 * (A.count + 1) ≤ 2 ^ 64)
    (records : Span (Seen A.G.p fun x => A.G.I x ∨ J x) arr (24 * A.count))
    (old : ∀ i < A.count, ∀ x ∈ [(0 : Word), 8, 16],
      readLE m (arr + word (24 * i) + x) 8 = readLE A.G.start (A.table + word (24 * i) + x) 8)
    (bytes : Span (Seen A.G.p fun x => A.G.I x ∨ J x) text script.length ∧
      ∀ i (h : i < script.length), m (text + word i) = script[i].toBitVec)
    (room : script.length ≤ size ∧ size < 2 ^ 63) (short : script.length < 2 ^ 31)
    (count : (q.num, word (n + q.less)) ∈ A.chosen q script text size) :
    CheckedArrives A.G.p t fun u => ∃ K : Word → Prop,
      (∀ x, A.G.I x ∨ J x → (A.G.I x ∨ K x) ∧ u.mem x = m x) ∧
        Relisted A q K cost n script arr capacity text size u := by
  obtain ⟨_, r, m1⟩ := t
  dsimp only at pc stack thread regs writes first last
  subst pc
  obtain ⟨self, base, more⟩ := regs
  have b := P.body (qs := []) nofun
  have low := b.low
  have fr := P.stage.frame
  have rowOwn := P.owned _ (.head _)
  have headOwn := P.owned _ (.tail _ (.head _))
  dsimp only at rowOwn headOwn
  have inputs : ∀ x, A.G.I x ∨ J x → m1 x = m x := fun x mem => writes x fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact headOwn.apart x mem
  have image : Mapped verify btcdRV64VerifyWitnessProgram m1 := fun i lt =>
    (inputs _ (code.self.2.1.2 i lt)).trans (code.self.2.2 i lt)
  have slot {o : Nat} {w : Word} (mem : (o, w) ∈ A.chosen q script text size)
      (inner : o + 8 ≤ 432) : readLE m1 (A.f + word o) 8 = w :=
    (writes.read (.single (headOwn.frame fr (off := o) inner).flip)).trans (P.words (o, w) mem)
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := which.slots
  have barrier := code.redeem.refill.barrier
  have whole : DisjointRead (StackPush.slot arr A.count) 24 A.f 432 := by
    have := (rowOwn.frame fr (off := 0) (l := 432) le_rfl).flip
    rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
  have head : DisjointRead (A.G.vm + 128) 24 A.f 432 := by
    have := (headOwn.frame fr (off := 0) (l := 432) le_rfl).flip
    rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
  have part {b : Word} {n : Nat} (h : DisjointRead (A.G.vm + 128) 24 b n) :
      DisjointRead (A.G.vm + 136) 8 b n := by
    have := h.storeField 8 8 (by decide)
    rwa [show A.G.vm + 128 + BitVec.ofNat 64 8 = A.G.vm + 136 from BitVec.add_assoc _ _ _] at this
  have flag : readLE m1 btcdRV64Barrier 4 = 0 :=
    (Taproot.read_kept inputs barrier.2.1).trans barrier.2.2
  have rowLined : (StackPush.slot arr A.count).toNat % 8 = 0 := by
    have := rowOwn.read.1
    rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have w1 : readLE m1 (A.f + word q.ptr) 8 = text := slot (by simp [Ask.chosen]) (by omega)
  have w2 : readLE m1 (A.f + word q.len) 8 = word script.length :=
    slot (by simp [Ask.chosen]) (by omega)
  have w3 : readLE m1 (A.f + word q.cap) 8 = word size := slot (by simp [Ask.chosen]) (by omega)
  have w4 : readLE m1 (A.f + 400) 8 = A.wit :=
    slot (o := 400) (by simp [Ask.chosen, Ask.words, WitnessStart.kept]) (by decide)
  have w5 : readLE m1 (A.f + word q.num) 8 = word (n + q.less) := slot count (by omega)
  have w6 : readLE m1 (A.f + 416) 8 = word A.room :=
    slot (o := 416) (by simp [Ask.chosen, Ask.words, WitnessStart.kept]) (by decide)
  have clear1 : DisjointRead (A.G.vm + 136) 8 btcdRV64Barrier 4 :=
    part fun i lt => headOwn.apart _ (barrier.2.1.2 i lt)
  have clear2 : DisjointRead (StackPush.slot arr A.count) 24 btcdRV64Barrier 4 :=
    fun i lt => rowOwn.apart _ (barrier.2.1.2 i lt)
  have limit : A.count < 2 ^ 31 := by omega
  refine ((which.code code.self.1).puts image stack self base more limit low.1 low.2.2
    w1 w2 w3 w4 w5 w6 H.engine H.stage.lined.1 rowOwn.write rowLined barrier.1 flag clear1 clear2
    (part head) whole).next fun ⟨_, r2, m2⟩ ⟨pc, link, sp, g, a10, a11, a12, mem⟩ => ?_
  dsimp only at pc link sp g a10 a11 a12 mem
  subst mem
  have all : Changes [(StackPush.slot arr A.count, 24), (A.G.vm + 128, 24)] m
      (listed m1 A.G.vm (StackPush.slot arr A.count) A.count text (word script.length)
        (word size)) := (writes.mono fun _ mem => .tail _ mem).trans listed_changes
  have inner : ∀ w ∈ A.chosen q script text size, w.1 + 8 ≤ 384 + 48 := fun w mem => by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [Ask.words, WitnessStart.kept, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · exact s5 w mem
  have same := P.write_kept (own := []) all
  have Q := P.write (own := []) all inner
  refine ⟨_, .refl, _, same, pc, link, sp, g.trans thread, ⟨a10, a11, a12⟩,
    Q.forget fun _ mem => List.mem_append_left _ (List.mem_append_left _ mem),
    ⟨rowOwn.read.1, fun i lt => .inr ⟨_, .head _, hits_offset lt⟩⟩, ?_⟩
  have gap : DisjointRead (StackPush.slot arr A.count) 24 (A.G.vm + 128) 24 :=
    ((List.pairwise_cons.mp P.apart.1).1 _ (.head _)).reads
  exact {
    header := listed_header gap first last
    room := fits
    fields := ⟨headOwn.read.1, fun i lt => .inr (.inr ⟨_, .tail _ (.head _), hits_offset lt⟩)⟩
    entry := {
      lined := lined
      record := ⟨⟨rowOwn.read.1, fun i lt => ⟨rowOwn.read.2 i lt,
        .inr (.inr ⟨_, .head _, hits_offset lt⟩)⟩⟩, listed_row⟩
      size := ⟨room.1, room.2, by omega⟩
      code := ⟨bytes.1.mono fun x s => ⟨s.1, (same x s.2).1⟩,
        fun i lt => ((same _ (bytes.1.2 i lt).2).2).trans (bytes.2 i lt)⟩ }
    records := by
      refine ⟨wide, fun i lt => ?_⟩
      by_cases low : i < 24 * A.count
      · have s := records.2 i low
        exact ⟨s.1, (same _ s.2).1⟩
      · have at_ : arr + word i = StackPush.slot arr A.count + word (i - 24 * A.count) := by
          rw [StackPush.slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
          congr 2
          omega
        have lt' : i - 24 * A.count < 24 := by omega
        change A.G.p.readable (arr + word i) ∧ _
        rw [at_]
        exact ⟨rowOwn.read.2 _ lt', .inr (.inr ⟨_, .head _, hits_offset lt'⟩)⟩
    away := by
      have clear {b : Word} {k : Nat} (span : Span (Seen A.G.p fun x => A.G.I x ∨ J x) b k) :
          ∀ i < k, Outside [(A.G.vm + 128, 24)] (b + word i) := fun i lt r one => by
        obtain rfl := List.mem_singleton.mp one
        exact headOwn.apart _ (span.2 i lt).2
      refine ⟨fun i lt => ?_, clear bytes.1⟩
      by_cases low : i < 24 * A.count
      · exact clear records i low
      · have at_ : arr + word i = StackPush.slot arr A.count + word (i - 24 * A.count) := by
          rw [StackPush.slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
          congr 2
          omega
        intro r one
        obtain rfl := List.mem_singleton.mp one
        rw [at_]
        exact Nat.le_of_not_lt fun hit => (List.pairwise_cons.mp P.apart.1).1 _ (.head _) _
          (hits_offset (by omega)) hit
    old := fun i lt x mem => by
      refine Eq.trans ?_ (old i lt x mem)
      have at_ (o : Nat) (fits : o + 8 ≤ 24) (inside : x = word o) :
          readLE (listed m1 A.G.vm (StackPush.slot arr A.count) A.count text (word script.length)
            (word size)) (arr + word (24 * i) + x) 8 = readLE m (arr + word (24 * i) + x) 8 := by
        rw [inside, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact Taproot.read_kept (fun x mem => (same x mem).2)
          ((records.mono fun _ s => s.2).field (24 * i + o) 8 (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact at_ 0 (by decide) rfl
      · exact at_ 8 (by decide) rfl
      · exact at_ 16 (by decide) rfl }

end BtcLean.Impl.ISA.RV64.WitnessStart
