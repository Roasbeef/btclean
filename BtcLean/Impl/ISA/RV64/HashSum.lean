import BtcLean.Impl.ISA.RV64.GoSha256.Fresh
import BtcLean.Impl.ISA.RV64.HashWrite

/-!
  # The code of the Sum method of btcd's SHA-256 digest on RV64 meets its contract

  Sum asks the Go runtime for a new slice, so the run uses the library of the runtime. The
  runtime may write its records, which the program cannot. The code of the hash functions must
  stay loaded after such a change, too.

  Checked claims:
  * From a legal call with a nil prefix the linked code and the runtime return a new slice with
    the hash.
-/

namespace BtcLean.Impl.ISA.RV64.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open HashRanges
open BtcLean.Impl.ISA.RV64.Runtime (Usable runtime plan ret take_spec kept_take Fits)
open Wide

variable {p q : Permissions} {A : GoBump writerAssert} {lib : Library} {s : State}
  {I : Word → Prop} {start : Memory} {depth : Nat} {msg : List UInt8}

/-- The runtime's reply to the request for 32 bytes. -/
theorem plan_bytes (pc : s.pc = btcdRV64GrowSliceBase) (size : s.regs 11 = 32)
    (type : s.regs 14 = btcdRV64ByteTypeBase) :
    plan A s = some (32, ret s (A.top s.mem) 32 32
      (A.take s.mem 32 fun i => s.mem (s.regs 10 + word i))) := by
  unfold plan
  dsimp only
  rw [pc]
  iterate 4 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, ite_eq_left type, size]
  rfl

/-- The runtime answers a planned call with room, and with nothing else. -/
theorem leads_planned {n : Nat} {t : State} {post : State → Prop}
    (eq : plan A s = some (n, t)) (fits : Fits p A n s t)
    (next : Leads p (runtime p A) t post) : Leads p (runtime p A) s post :=
  .call ⟨n, t, eq, fits⟩ ⟨t, n, eq, fits⟩ fun u ⟨k, same, _⟩ => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans eq))
    exact next

/-- The code of Sum returns with the reply of the specification. -/
theorem leads_sum (prog : HashProgram q s.mem) (loose : p.Looser q)
    (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) (u : Usable p A) (marks : A.marks)
    (enter : GoEnter p A.strict depth 40 btcdRV64ShaSumBase btcdRV64ShaSum I start s)
    (sink : GoSink p A.strict ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem)
    (fits : msg.length < 2 ^ 61) (nil : s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ s.regs 13 = 0)
    (room : A.strict.charge 32 ≤ A.strict.room s.mem) (deep : 840 ≤ depth) :
    Leads p (runtime p A) s (HashReplied p A.strict s) := by
  have link := link_even enter.even
  have f := enter.frame
  have at_ := enter.pc
  obtain ⟨sd, ad, gd, dm⟩ := sink_apart (n := 528) (k := 32) f marks sink (by omega) (by decide)
  have low := below (n := 528) f (by omega) (by decide)
  have high := HashRanges.args (k := 32) f (by decide)
  have flag := flag f marks
  have marked := flag_apart (n := 528) (k := 32) f marks (by omega) (by decide)
  obtain ⟨pc, r, m⟩ := s
  dsimp only at *
  subst at_
  have code := prog.within loose
  have call : GoSha256.SumCall p m r msg := {
    link := link
    stack := low
    args := high
    guard := guard f
    flag := flag
    room := HashRanges.room f rfl rfl (by omega)
    digest := ⟨sink.aligned, sink.read⟩
    stream := sink.stream
    total := by omega
    apart := by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, List.Pairwise.nil]
      exact ⟨⟨below_args f (by omega) (by decide), below_apart f (guard_off f) (by omega),
        marked.1, sd⟩, ⟨args_apart f (guard_off f) (by decide), marked.2, ad⟩,
        ⟨guard_flag, gd⟩, dm.symm⟩ }
  refine (alone (GoSha256.leads_ask code.hash160.sha idle_frozen call nil.1 nil.2.1
    nil.2.2)).bind fun ⟨_, v, h⟩ ⟨at_, back, v10, v11, v12, v13, v14, stage⟩ => ?_
  dsimp only at *
  subst at_
  obtain ⟨-, top, routine, saved, ptr, size, cap, hash, changes⟩ := stage
  have slots {x : Word} (mine : A.Record x) : Outside [(r 2 + 8#64, 32)] x :=
    Runtime.slot_off (off := 8) (k := 32) f (by dsimp only; omega) mine
  have first : GoEffect p writerAssert A.strict (r 2) [(r 2 + 8#64, 32)] 0 m h :=
    effect f marks (n := 528) (by omega) (changes.mono (by simp)) fun _ => slots
  have still : ∀ x, ¬p.writable x → h x = m x := fixed_of changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨low.write, high.write, flag.write⟩)
  have left : A.strict.charge 32 ≤ A.strict.room h := room.trans first.grown.room
  obtain ⟨-, read, write, free, live, -, second⟩ :=
    take_spec (sp := r 2) (rs := [(r 2 + 8#64, 32)]) u left fun i => h (v 10 + word i)
  have kept := kept_take u left fun i => h (v 10 + word i)
  refine leads_planned (plan_bytes rfl v11 v14) ⟨left, kept⟩ ?_
  have spare : ∀ x, I x → Outside [(r 2 + 8#64, 32)] x := fun x mem => by
    simp only [Outside, List.mem_singleton, forall_eq]
    exact f.spare (l := 8) (by dsimp only; omega) x mem
  have f1 := f.after first spare
  have f2 := f1.after second spare
  have keep : Frozen q m (A.take h 32 fun i => h (v 10 + word i)) := fun x no =>
    (kept.1 x (fun write => no ((grants x).mpr (.inl write)))
      fun mine => no ((grants x).mpr (.inr mine))).trans
        (still x fun write => no ((grants x).mpr (.inl write)))
  have code2 := (prog.frozen keep).within loose
  have own {x : Word} (at_ : Hits (r 2 - 528#64, 528) x ∨ Hits (r 2 + 8#64, 32) x) :
      A.strict.live h x ∧ ¬A.Record x := by
    refine ⟨?_, fun mine => ?_⟩
    · rcases at_ with low' | high'
      · obtain ⟨floor, wide⟩ := ends f
        have base := StackArea.below_nat (sp := r 2) (k := 528) (by omega)
        change (r 2 - 528#64).toNat = _ at base
        unfold Hits at low'
        rw [BitVec.toNat_sub] at low'
        dsimp only at low'
        have := x.isLt
        exact f1.used.whole x (by omega) (by dsimp only; omega)
      · obtain ⟨i, lt, rfl⟩ := high'.offset
        change i < 32 at lt
        rw [show r 2 + 8#64 + word i = r 2 + word (8 + i) by
          rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]]
        exact (f1.used.area.2 (8 + i) (by dsimp only; omega)).live
    · have away := f.held.records x mine
      rcases at_ with low' | high'
      · exact below_apart (r := (x, 1)) (n := 528) f (fun y hit => by
          obtain ⟨i, lt, rfl⟩ := hit.offset
          obtain rfl : i = 0 := by change i < 1 at lt; omega
          exact (BitVec.add_zero x).symm ▸ away) (by omega) x low' (by
            rw [Hits, BitVec.sub_self]; exact Nat.one_pos)
      · exact slots mine _ (List.mem_singleton_self _) |>.not_gt high'
  have same {x : Word} (at_ : Hits (r 2 - 528#64, 528) x ∨ Hits (r 2 + 8#64, 32) x) :
      A.take h 32 (fun i => h (v 10 + word i)) x = h x := by
    obtain ⟨used, user⟩ := own at_
    rw [GoBump.take, ite_eq_right fun inside => ?_, GoBump.settle_off user]
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at bad
    exact bad used
  have read_same {off k : Nat} (le : off + k ≤ 528) :
      Span (fun x => Hits (r 2 - 528#64, 528) x ∨ Hits (r 2 + 8#64, 32) x)
        (r 2 - 528#64 + word off) k := by
    refine ⟨?_, fun i lt => .inl ?_⟩
    · have wide := low.write.1
      dsimp only at wide
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [Hits, BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word,
        ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      dsimp only
      omega
  have slot_same {off : Nat} (le : off + 8 ≤ 32) :
      Span (fun x => Hits (r 2 - 528#64, 528) x ∨ Hits (r 2 + 8#64, 32) x)
        (r 2 + 8#64 + word off) 8 := by
    refine ⟨?_, fun i lt => .inr ?_⟩
    · have wide := high.write.1
      dsimp only at wide
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [Hits, BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word,
        ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      dsimp only
      omega
  have down (k : Nat) (le : k ≤ 528) :
      r 2 - BitVec.ofNat 64 k = r 2 - 528#64 + word (528 - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [word, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have up (k : Nat) (le : 8 ≤ k) : r 2 + BitVec.ofNat 64 k = r 2 + 8#64 + word (k - 8) := by
    rw [word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le le]
  have apart_new {b : Word × Nat} (at_ : ∀ x, Hits b x →
      Hits (r 2 - 528#64, 528) x ∨ Hits (r 2 + 8#64, 32) x) : Apart b (A.top h, 32) := by
    intro x hit other
    obtain ⟨i, lt, rfl⟩ := other.offset
    exact free i lt (own (at_ _ hit)).1
  have stage : GoSha256.SumStage p (A.take h 32 fun i => h (v 10 + word i)) r msg
      (ret ⟨517136#64, v, h⟩ (A.top h) 32 32 (A.take h 32 fun i => h (v 10 + word i))).regs
      (A.take h 32 fun i => h (v 10 + word i)) := {
    prog := code2.hash160.sha
    top := top
    routine := routine
    link := by
      rw [← saved, down 224 (by decide)]
      exact Spend.TxRead.Spans.keep (fun _ => same) (read_same (by decide))
    ptr := by
      rw [← ptr, up 16 (by decide)]
      exact Spend.TxRead.Spans.keep (fun _ => same) (slot_same (by decide))
    size := by
      rw [← size, up 24 (by decide)]
      exact Spend.TxRead.Spans.keep (fun _ => same) (slot_same (by decide))
    cap := by
      rw [← cap, up 32 (by decide)]
      exact Spend.TxRead.Spans.keep (fun _ => same) (slot_same (by decide))
    hash := by
      rw [← hash, down 176 (by decide)]
      exact Core.Sha.slice_congr fun i lt => same ((read_same (k := 32) (by decide)).2 i lt)
    changes := .refl }
  have dst : Owned p.readable p.writable 1 (A.top h, 32) := ⟨⟨Nat.mod_one _, read⟩, write⟩
  rw [show ret ⟨517136#64, v, h⟩ (A.top h) 32 32 (A.take h 32 fun i => h (v 10 + word i)) =
    ⟨4179638#64, (ret ⟨517136#64, v, h⟩ (A.top h) 32 32
      (A.take h 32 fun i => h (v 10 + word i))).regs,
      A.take h 32 fun i => h (v 10 + word i)⟩ from congrArg (State.mk · _ _) back]
  refine (alone (GoSha256.leads_grown idle_frozen call nil.2.1 stage rfl dst
    (three (below_args f (by omega) (by decide)) (apart_new fun _ => .inl)
      (apart_new fun _ => .inr)))).mono fun t done => ?_
  generalize A.take h 32 (fun i => h (v 10 + word i)) = heap at *
  generalize A.top h = o at *
  obtain ⟨pc, sp, g, writes, q10, q11, q12, bytes⟩ := done
  replace writes : Changes [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (o, 32)] heap t.mem := writes
  replace q10 : t.regs 10 = o := q10
  replace q12 : t.regs 12 = 32 := q12
  have third : GoEffect p writerAssert A.strict (r 2) [(o, 32), (r 2 + 8#64, 32)] 0 heap t.mem := by
    refine effect f2 marks (n := 528) (by omega) (writes.mono (by simp)) fun x mine => ?_
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · by_contra! inside
      have bad := free _ inside
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at bad
      exact bad (A.strict.self h x mine)
    · exact slots mine _ mem
  have fresh : ∀ i, i < 32 → ¬A.strict.live m (o + word i) := fun i lt used =>
    free i lt (first.grown.live _ used)
  refine {
    back := ⟨pc, sp, g⟩
    fixed := fun x no user => ?_
    write := other (a := btcdRV64ShaSumBase) rfl (by decide)
    sum := fun _ => ⟨q11, ?_, q10.symm ▸ read, q10.symm ▸ fresh, ?_, ?_, ?_⟩
    sha256 := other (a := btcdRV64ShaSumBase) rfl (by decide)
    ripemd160 := other (a := btcdRV64ShaSumBase) rfl (by decide)
    sha1 := other (a := btcdRV64ShaSumBase) rfl (by decide)
    hash160 := other (a := btcdRV64ShaSumBase) rfl (by decide) }
  · refine (fixed_of writes ?_ x no).trans ((kept.1 x no user).trans (still x no))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨low.write, high.write, write⟩
  · rw [q12]
    decide
  · rw [q10]
    exact fun i lt => third.grown.live _ (live i lt)
  · rw [q10, Core.Sha.argument_slice, sink.stream.finish]
    exact bytes
  · have all := (first.trans second).absorb fresh third
    rwa [Nat.zero_add, Nat.add_zero] at all

end BtcLean.Impl.ISA.RV64.HashMachine
