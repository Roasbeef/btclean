import BtcLean.Impl.ISA.RV64.WitnessStartAppend
import BtcLean.Impl.ISA.RV64.WitnessStartGrown

/-!
  # verifyWitnessProgram makes the list of scripts longer on RV64

  Checked claims:
  * `Chosen.lists`: after the parser every run comes to the call of setStack, and the
    list of the engine has the script as its last entry. A full list moves to a new
    array.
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
  {text : Word} {e depth fee cost size n : Nat} {t : State} {post : State → Prop}

/-- The header of the list still has its first value. -/
private theorem header (H : Seated A lib e depth fee)
    (C : Chosen A q J cost script text size t) :
    NewEngine.SliceAt t.mem (A.G.vm + 128) A.table (word A.count) (word A.capacity) := by
  have mem : ((A.G.vm + 128, 24) : Word × Nat) ∈ A.own :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have same : ∀ x, Hits (A.G.vm + 128, 24) x → t.mem x = A.G.start x := by
    rcases C.site.phase.old _ mem with ⟨-, same⟩ | free
    · exact same
    · intro x hit
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact absurd ((H.mine _ mem).safe.2 i lt).live (free _ hit)
  have span : Span (fun x => Hits (A.G.vm + 128, 24) x) (A.G.vm + 128) 24 :=
    ⟨(H.mine _ mem).read.1, fun i lt => hits_offset lt⟩
  obtain ⟨h0, h1, h2⟩ := H.list.1
  exact ⟨(Taproot.read_kept same (span.field 0 8 (by decide))).trans h0,
    (Taproot.read_kept same (span.field 8 8 (by decide))).trans h1,
    (Taproot.read_kept same (span.field 16 8 (by decide))).trans h2⟩

/-- The list has room for the script. -/
private theorem fitting (H : Seated A lib e depth fee) (which : Which q)
    (C : Chosen A q J cost script text size t)
    (count : (q.num, word (n + q.less)) ∈ A.chosen q script text size)
    (less : A.count < A.capacity) (small : A.capacity < 2 ^ 31) :
    CheckedArrives A.G.p t fun u => ∃ K : Word → Prop, (∀ x, J x → A.G.I x ∨ K x) ∧
      Relisted A q K cost n script A.table A.capacity text size u := by
  have own : A.own = [(StackPush.slot A.table A.count, 24), (A.G.vm + 128, 24)] := by
    rw [Ask.own, Ask.spare, ite_eq_left less]
    rfl
  have code := C.site.code H.code
  have list := header H C
  have P := C.site.phase
  have low := C.site.spans
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, -⟩, nil, bytes, room, short⟩ := C
  dsimp only at pc stack thread nil bytes code list P low
  subst pc
  have saved : readLE m (A.f + 392) 8 = A.G.vm := P.words (392, A.G.vm)
    (by simp [Ask.chosen, Ask.words, WitnessStart.kept])
  refine ((which.code code.self.1).fits code.self.2.2 stack nil less small low.1 low.2.2 saved
    H.stage.read H.stage.lined.1 list).next
    fun u ⟨pc, sp, g, r5, r10, r11, mem⟩ => ?_
  replace mem : u.mem = m := mem
  replace P : Phase A.G J A.f A.d 384 32 A.own
      [(StackPush.slot A.table A.count, 24), (A.G.vm + 128, 24)] A.G.start cost
      (A.chosen q script text size) m := by
    rw [← own]
    exact P
  have first : readLE u.mem (A.G.vm + 128) 8 = A.table := by
    have := list.1
    rwa [show A.G.vm + 128 + 0 = A.G.vm + 128 from BitVec.add_zero _, ← mem] at this
  have last : readLE u.mem (A.G.vm + 144) 8 = word A.capacity := by
    have := list.2.2
    rwa [show A.G.vm + 128 + 16 = A.G.vm + 144 from BitVec.add_assoc _ _ _, ← mem] at this
  have wide := H.list.2.2
  refine (appends H which P code pc sp (g.trans thread) ⟨r5, r10, r11⟩ (mem ▸ .refl) first last
    less small H.list.2.1 (by omega) ?_ ?_ bytes room short count).next
    fun v ⟨K, keep, R⟩ => ⟨v, .refl, K, fun x new => (keep x (.inr new)).1, R⟩
  · exact H.records.mono fun _ s => ⟨s.1, .inl s.2⟩
  · intro i lt x mem
    have part (o : Nat) (fits : o + 8 ≤ 24) : readLE m (A.table + word (24 * i) + word o) 8 =
        readLE A.G.start (A.table + word (24 * i) + word o) 8 := by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact Taproot.read_kept P.same
        ((H.records.mono fun _ s => s.2).field (24 * i + o) 8 (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact part 0 (by decide)
    · exact part 8 (by decide)
    · exact part 16 (by decide)

/-- The header after the function stores the new array. -/
private theorem renewed {m : Memory} {vm arr more : Word} :
    Changes [(vm + 128, 24)] m (storeLE 8 (storeLE 8 m (vm + 144) more) (vm + 128) arr) ∧
      readLE (storeLE 8 (storeLE 8 m (vm + 144) more) (vm + 128) arr) (vm + 128) 8 = arr ∧
      readLE (storeLE 8 (storeLE 8 m (vm + 144) more) (vm + 128) arr) (vm + 144) 8 = more := by
  refine ⟨((Changes.store (.head _) (off := 16) (by decide) (BitVec.add_assoc _ _ _).symm _
    _)).trans (Changes.store (.head _) (off := 0) (by decide) (BitVec.add_zero _).symm _ _),
    Scan.read_eight _ _ _, ?_⟩
  exact ((Segwit.gap_disjoint (sp := vm) (b := 128) (k := 8) (c := 144) (n := 8) (by decide)
    (by decide) (by decide)).read_store _ _).trans (Scan.read_eight _ _ _)

/-- A full list moves to a new array. -/
private theorem growing (H : Seated A lib e depth fee) (which : Which q)
    (C : Chosen A q J cost script text size t)
    (count : (q.num, word (n + q.less)) ∈ A.chosen q script text size)
    (full : A.count = 2 ∧ A.capacity = 2) (rich : A.G.H.charge 96 ≤ A.G.H.room t.mem)
    (next : ∀ u arr K, (∀ x, J x → A.G.I x ∨ K x) →
      Relisted A q K (cost + A.G.H.charge 96) n script arr 4 text size u →
        Served A.G.p lib post u) : Served A.G.p lib post t := by
  have own : A.own = [(A.G.vm + 128, 24)] := by
    rw [Ask.own, Ask.spare, ite_eq_right (by omega)]
    rfl
  have code := C.site.code H.code
  have list := header H C
  have P := C.site.phase
  have low := C.site.spans
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, -⟩, nil, bytes, room, short⟩ := C
  dsimp only at pc stack thread nil bytes code list P low rich
  subst pc
  have saved : readLE m (A.f + 392) 8 = A.G.vm := P.words (392, A.G.vm)
    (by simp [Ask.chosen, Ask.words, WitnessStart.kept])
  rw [full.1, full.2] at list
  obtain ⟨-, -, -, -, -, -, even⟩ := which.slots
  have rows := H.records
  rw [full.1] at rows
  refine .block ((which.code code.self.1).grows code.self.2.2 stack nil (by decide) low.1 low.2.2
    saved H.stage.read H.stage.lined.1 list) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, a11, a12, a13, a14, mem⟩
  dsimp only at pc link sp g a10 a11 a12 a13 a14 mem
  subst pc m1
  refine grown (P.body nofun) code.redeem link even sp (g.trans thread) ⟨a10, a11, a12, a13, a14⟩
    (rows.mono fun _ s => ⟨s.1, .inl s.2⟩) ?_ rich ?_
  · rcases which with rfl | rfl | ⟨n, rfl⟩ <;> rfl
  rintro ⟨_, r2, m2⟩ pc sp2 g2 b11 b12 body lined read write free live copied
  dsimp only at pc sp2 g2 b11 b12 body lined read write free live copied
  generalize arrIs : r2 10 = arr at *
  subst pc
  replace P : Phase A.G J A.f A.d 384 32 A.own [(A.G.vm + 128, 24)] A.G.start cost
      (A.chosen q script text size) m := by
    rw [← own]
    exact P
  have fr := P.stage.frame
  have slotIs : StackPush.slot arr 2 = arr + word 48 := rfl
  have flat : arr.toNat + 96 ≤ 2 ^ 64 := read.1
  have tail : GoOwned A.G.p A.G.H ⟨A.f, A.d, 432⟩ (fun x => A.G.I x ∨ J x ∨ Hits (arr, 48) x)
      (StackPush.slot arr 2) 24 m2 := by
    have free' (i : Nat) (lt : i < 24) : ¬A.G.H.live m (arr + word 48 + word i) := by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact free (48 + i) (by omega)
    have o := GoOwned.fresh (o := arr + word 48) (n := 24) (heap := m2) fr
      (read.field 48 24 (by decide)) (write.field 48 24 (by decide)) free' fun i lt => by
        rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact live (48 + i) (by omega)
    rw [slotIs]
    refine { o with apart := fun x mem => ?_ }
    rcases or_assoc.mpr mem with old | new
    · exact o.apart x old
    · obtain ⟨i, lt, rfl⟩ := new.offset
      dsimp only at lt ⊢
      have := arr.isLt
      rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
  have Q := P.close (K := Hits (arr, 48)) (mine := [(StackPush.slot arr 2, 24)]) body (by decide)
    nofun (fun x hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact live i (by dsimp only at lt; omega)) (fun x hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact free i (by dsimp only at lt; omega)) (fun r one => by
      obtain rfl := List.mem_singleton.mp one
      refine ⟨tail, fun x hit => ?_⟩
      obtain ⟨i, lt, rfl⟩ := hit.offset
      dsimp only at lt ⊢
      rw [slotIs, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact free (48 + i) (by omega)) (List.pairwise_singleton _ _) (fun _ _ _ _ => nofun)
  have keep := Phase.kept (K := Hits (arr, 48)) body
  have code2 := H.code (fun x => J x ∨ Hits (arr, 48) x) m2 Q.same
  have barrier := code2.redeem.refill.barrier
  have headOwn := Q.owned (A.G.vm + 128, 24) (.tail _ (.head _))
  have apart : DisjointRead (A.G.vm + 144) 8 btcdRV64Barrier 4 := by
    have : DisjointRead (A.G.vm + 128) 24 btcdRV64Barrier 4 := fun i lt =>
      headOwn.apart _ (barrier.2.1.2 i lt)
    have part := this.storeField 16 8 (by decide)
    rwa [show A.G.vm + 128 + BitVec.ofNat 64 16 = A.G.vm + 144 from BitVec.add_assoc _ _ _]
      at part
  have low2 := body.low
  have saved2 : readLE m2 (A.f + 392) 8 = A.G.vm := body.words (392, A.G.vm)
    (by simp [Ask.chosen, Ask.words, WitnessStart.kept])
  refine .block ((which.code code.self.1).renews code2.self.2.2 sp2 arrIs rfl low2.1 low2.2.2
    saved2 H.engine H.stage.lined.1 barrier.1 barrier.2.2 apart) ?_
  rintro u ⟨pc, sp3, g3, r5, r10, r11, mem⟩
  obtain ⟨writes, first, last⟩ := renewed (m := m2) (vm := A.G.vm) (arr := arr) (more := r2 12)
  rw [← mem] at writes first last
  rw [b12] at last
  have Q' : Phase A.G (fun x => J x ∨ Hits (arr, 48) x) A.f A.d 384 32 A.own
      [(StackPush.slot arr A.count, 24), (A.G.vm + 128, 24)] A.G.start (cost + A.G.H.charge 96)
      (A.chosen q script text size) m2 := by
    rw [full.1]
    exact Q
  refine .block (appends H which Q' code2 pc sp3 (g3.trans g2)
    ⟨r5, r10, r11.trans (b11.trans (by rw [full.1]; rfl))⟩ writes first last
    (capacity := 4) (by omega) (by decide) lined (by omega) ?_ ?_ ?_ room short count)
    fun v ⟨K, more, R⟩ => next v arr K (fun x new => (more x (.inr (.inl new))).1) R
  · rw [full.1]
    refine ⟨by omega, fun i lt => ⟨read.2 i (by omega), .inr (.inr (hits_offset lt))⟩⟩
  · intro i lt x mem
    have part (o : Nat) (fits : o + 8 ≤ 24) : readLE m2 (arr + word (24 * i) + word o) 8 =
        readLE A.G.start (A.table + word (24 * i) + word o) 8 := by
      rw [BitVec.add_assoc, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      refine (ScriptStack.read_moved fun k small => ?_).trans (Taproot.read_kept P.same
        ((rows.mono fun _ s => s.2).field (24 * i + o) 8 (by omega)))
      rw [BitVec.add_assoc, BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact copied (24 * i + o + k) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact part 0 (by decide)
    · exact part 8 (by decide)
    · exact part 16 (by decide)
  · exact ⟨bytes.1.mono fun x s => ⟨s.1, (keep x s.2).1⟩,
      fun i lt => ((keep _ (bytes.1.2 i lt).2).2).trans (bytes.2 i lt)⟩

/-- After the parser the script gets into the list, and the function calls setStack. -/
theorem Chosen.lists (C : Chosen A q J cost script text size t)
    (H : Seated A lib e depth fee) (which : Which q)
    (count : (q.num, word (n + q.less)) ∈ A.chosen q script text size)
    (rich : A.G.H.charge 96 ≤ A.G.H.room t.mem)
    (next : ∀ u arr capacity K, (∀ x, J x → A.G.I x ∨ K x) →
      Relisted A q K (cost + A.G.H.charge 96) n script arr capacity text size u →
        Served A.G.p lib post u) : Served A.G.p lib post t := by
  rcases H.space with full | ⟨less, small⟩
  · exact growing H which C count full rich fun u arr K => next u arr 4 K
  · exact .block (fitting H which C count less small) fun u ⟨K, keep, R⟩ =>
      next u A.table A.capacity K keep { R with phase := R.phase.raise (Nat.le_add_right _ _) }

end BtcLean.Impl.ISA.RV64.WitnessStart
