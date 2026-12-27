import BtcLean.Impl.ISA.RV64.WitnessStartAnswer
import BtcLean.Impl.ISA.RV64.WitnessStartHashed
import BtcLean.Impl.ISA.RV64.WitnessStartKey
import BtcLean.Impl.ISA.RV64.WitnessStartTail

/-!
  # verifyWitnessProgram on RV64

  Checked claims:
  * `Asked.runs_any`: for any version-zero program and any witness the function returns nil
    exactly if the program starts a script. Then the script is the last entry of the
    list, and its stack is the main stack. The case that a script starts with more than 1,000
    items is a premise of this theorem.
  * `Asked.runs`: with at most 1,001 items this case does not occur.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (payCost)

variable {A : Ask} {lib : Library} {e depth fee turn copy off cost : Nat} {t : State}
  {r : Nat → Word} {rest : List Item} {x : Item} {post : State → Prop}

/-- An error block gives the answer that there is no script. -/
private theorem refuses {J : Word → Prop} (H : Asked A lib e depth fee turn copy)
    (S : A.At J A.own 0 A.words off t) (at_ : off ∈ [310, 620, 862, 914, 968, 1622, 1508])
    (no : ∀ script stack, ¬A.Opens script stack) :
    Served A.G.p lib (Answer A (A.price turn copy)) t := by
  have rich := H.rich
  refine (S.fails at_ (S.code H.code) (.head _) H.even rfl
    (by simp [Ask.words, WitnessStart.kept]) (S.phase.room (by omega))).mono fun u ⟨leaves, bad⟩ =>
      .inl ⟨bad, leaves.raise (fun _ => List.mem_append_left _) ?_, no⟩
  unfold Ask.price
  omega

/-- A program of 20 bytes. -/
private theorem key_runs (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t)
    (args : t.regs 10 = A.G.vm ∧ t.regs 11 = A.wit ∧ t.regs 12 = word A.items.length)
    (size : A.program.length = 20) : Served A.G.p lib (Answer A (A.price turn copy)) t := by
  by_cases two : A.items.length = 2
  · refine keyed H S args.1 (args.2.2.trans (by rw [two]; rfl)) size fun u J text C => ?_
    refine C.finishes (front := []) H (.inl rfl) rfl rfl (show A.items.length ≤ 1000 by omega)
      le_rfl
      (fun v K arr capacity short W => .done (.inr ⟨K, _, arr, capacity, _, _, _,
        (show A.items.length ≤ 1000 by omega), (Ask.starts_key size).mpr ⟨two, rfl, rfl, short⟩,
        W⟩))
      fun v ⟨x, mem, long⟩ leaves bad => .done (.inl ⟨bad, leaves, fun script stack starts => ?_⟩)
    exact absurd (((Ask.starts_key size).mp starts).2.2.2 x mem) (Nat.not_le.mpr long)
  have few := H.few
  have code := S.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P args code
  subst pc
  refine .block (miscounts code.self.1 code.self.2.2 args.1 args.2.2 (by omega) two
    (size ▸ (H.now P A.own_rs).1)) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
  dsimp only at pc sp g mem
  subst m1
  exact refuses H ⟨pc, sp.trans stack, g.trans thread, P⟩ (by decide) fun script stack starts =>
    two ((Ask.starts_key size).mp starts).1

/-- A program of 32 bytes. -/
private theorem hash_runs (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t)
    (args : t.regs 10 = A.G.vm ∧ t.regs 11 = A.wit ∧ t.regs 12 = word A.items.length)
    (size : A.program.length = 32) (done : ∀ u, Answer A (A.price turn copy) u → post u)
    (many : ∀ u x rest, A.items = x :: rest → 1000 < rest.length →
      Sha256.sha256 x.bytes = A.program → x.bytes.length ≤ 10000 → Spend.Parses x.bytes →
      Chosen A hashSite (fun _ => False) turn x.bytes x.ptr x.cap u → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have few := H.few
  have code := S.code H.code
  cases items : A.items with
  | nil =>
    rw [items] at args
    obtain ⟨_, r, m⟩ := t
    obtain ⟨pc, stack, thread, P⟩ := S
    dsimp only at pc stack thread P args code
    subst pc
    refine .block (lacks code.self.1 code.self.2.2 args.1 args.2.2 (size ▸ (H.now P A.own_rs).1)) ?_
    rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
    dsimp only at pc sp g mem
    subst m1
    exact (refuses H ⟨pc, sp.trans stack, g.trans thread, P⟩ (by decide) fun script stack =>
      Ask.starts_empty size items).mono done
  | cons x rest =>
  by_cases short : x.bytes.length ≤ 10000
  · refine hashed H S args size items short (fun u hash parses C => ?_)
      fun u no leaves bad => .done (done _ (.inl ⟨bad,
        leaves.raise (fun _ => List.mem_append_left _) ?_, fun script stack starts => ?_⟩))
    · by_cases big : 1000 < rest.length
      · exact many u x rest items big hash short parses C
      refine C.finishes (front := [x]) H (.inr rfl) items rfl (Nat.le_of_not_lt big)
        (Nat.le_add_left _ _)
        (fun v K arr capacity all W => .done (done _ (.inr ⟨K, _, arr, capacity, _, _, _,
          Nat.le_of_not_lt big, (Ask.starts_hash size items).mpr
          ⟨hash, short, parses, rfl, rfl, all⟩, W⟩)))
        fun v ⟨y, mem, long⟩ leaves bad => .done (done _ (.inl ⟨bad, leaves,
          fun script stack starts => ?_⟩))
      exact absurd (((Ask.starts_hash size items).mp starts).2.2.2.2.2 y mem) (Nat.not_le.mpr long)
    · unfold Ask.price
      omega
    · have := (Ask.starts_hash size items).mp starts
      exact no this.1 this.2.2.1
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P args code
  subst pc
  have W := H.witness.kept (J := A.G.I) (heap := m) fun x mem => ⟨mem, P.same x mem⟩
  rw [items] at W args few
  rw [List.length_cons] at few
  have item := W.bytes x (.head _)
  have row : Span A.G.p.readable (StackPush.slot A.wit rest.length) 24 :=
    (W.table.field (24 * rest.length) 24 (by rw [List.length_cons]; omega)).mono fun _ s => s.1
  have lined : (StackPush.slot A.wit rest.length).toNat % 8 = 0 := by
    have := W.lined
    rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine .block (exceeds code.self.1 code.self.2.2 args.1 args.2.1 args.2.2 (by omega)
    (size ▸ (H.now P A.own_rs).1) row lined W.rows.1.2.1 (lt_of_le_of_lt item.2.2.1 item.2.2.2)
    (Nat.lt_of_not_le short)) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
  dsimp only at pc sp g mem
  subst m1
  exact (refuses H ⟨pc, sp.trans stack, g.trans thread, P⟩ (by decide) fun script stack starts =>
    short ((Ask.starts_hash size items).mp starts).2.1).mono done

/-- verifyWitnessProgram for a version-zero program and for any number of items. -/
theorem Asked.runs_any (H : Asked A lib e depth fee turn copy)
    (ret : r 1 = A.link) (stack : r 2 = A.f + word 384) (thread : r 27 = A.G.g)
    (args : r 10 = A.G.vm ∧ r 11 = A.wit ∧ r 12 = word A.items.length ∧ r 13 = word A.room)
    (done : ∀ u, Answer A (A.price turn copy) u → post u)
    (many : ∀ u x rest, A.items = x :: rest → 1000 < rest.length → A.program.length = 32 →
      Sha256.sha256 x.bytes = A.program → x.bytes.length ≤ 10000 → Spend.Parses x.bytes →
      Chosen A hashSite (fun _ => False) turn x.bytes x.ptr x.cap u → Served A.G.p lib post u) :
    Served A.G.p lib post ⟨verify, r, A.G.start⟩ := by
  have code := H.code (fun _ => False) A.G.start fun _ _ => rfl
  rw [show A.G.later (fun _ => False) A.G.start = A.G by
    simp only [Handler.Ground.later, or_false]] at code
  refine .block (enters (own := A.own) (rs := A.own) H.stage le_rfl code.self ret stack thread args
    (fun q mem => ⟨mem, H.mine q mem⟩) H.apart) fun t ⟨S, a10, a11, a12⟩ => ?_
  replace S : A.At (fun _ => False) A.own 0 A.words 52 t := by
    rw [Ask.words, H.total]
    exact S
  by_cases one : A.program.length = 20
  · exact (key_runs H S ⟨a10, a11, a12⟩ one).mono done
  by_cases two : A.program.length = 32
  · exact hash_runs H S ⟨a10, a11, a12⟩ two done fun u x rest items big =>
      many u x rest items big two
  have code := S.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P a10 a11 a12 code
  subst pc
  refine .block (mismeasured code.self.1 code.self.2.2 a10 H.short one two (H.now P A.own_rs).1) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
  dsimp only at pc sp g mem
  subst m1
  exact (refuses H ⟨pc, sp.trans stack, g.trans thread, P⟩ (by decide) fun script stack =>
    Ask.starts_other one two).mono done

/-- verifyWitnessProgram for a version-zero program and at most 1,001 items. -/
theorem Asked.runs (H : Asked A lib e depth fee turn copy) (few : A.items.length ≤ 1001)
    (ret : r 1 = A.link) (stack : r 2 = A.f + word 384) (thread : r 27 = A.G.g)
    (args : r 10 = A.G.vm ∧ r 11 = A.wit ∧ r 12 = word A.items.length ∧ r 13 = word A.room) :
    Served A.G.p lib (Answer A (A.price turn copy)) ⟨verify, r, A.G.start⟩ := by
  refine H.runs_any ret stack thread args (fun _ => id) fun u x rest items big => ?_
  rw [items, List.length_cons] at few
  omega

end BtcLean.Impl.ISA.RV64.WitnessStart
