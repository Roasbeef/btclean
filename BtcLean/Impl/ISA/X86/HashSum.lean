import BtcLean.Impl.ISA.X86.GoSha256.Fresh
import BtcLean.Impl.ISA.X86.HashGrows
import BtcLean.Impl.ISA.X86.HashWrite

/-!
  # The code of the Sum method of btcd's SHA-256 digest on x86-64 meets its contract

  Sum asks the Go runtime for a new slice, so the run uses the library of the runtime. The
  runtime may write its records, which the program cannot. The code of the hash functions must
  stay loaded after such a change, too.

  Checked claims:
  * From a legal call with a nil prefix the linked code and the runtime return a new slice with
    the hash.
-/

namespace BtcLean.Impl.ISA.X86.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.HashRanges (below args guard flag guard_off guard_flag)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open HashRanges
open Wide

variable {p q : Permissions} {H : GoHeap} {lib : Library} {s : State} {I : Word → Prop}
  {start : Memory} {depth : Nat} {msg : List UInt8}

/-- Equal bytes read as the same word. -/
private theorem read_keep {m heap : Memory} {a : Word} : ∀ {n : Nat},
    Span (fun x => heap x = m x) a n → readLE heap a n = readLE m a n
  | 0, _ => rfl
  | n + 1, same => by
    rw [readLE, readLE, read_keep ⟨by have := same.1; omega, fun i lt => same.2 i (by omega)⟩,
      same.2 n (by omega)]

/-- The code of Sum returns with the reply of the specification. -/
theorem leads_sum (u : X86.Canonical p) (prog : HashProgram q s.fsBase (s.regs 14) s.mem)
    (loose : p.Looser q) (grants : ∀ x, writes q x ↔ p.writable x ∨ H.records x)
    (grows : GrowsHash p lib H) (marks : H.marks)
    (low : ∀ x, H.records x → x.toNat < H.floor) (df : Forward s.regs)
    (enter : GoEnter p H depth 40 btcdAMD64ShaSumBase btcdAMD64ShaSum I start s)
    (sink : GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem)
    (fits : msg.length < 2 ^ 61) (nil : s.regs 3 = 0 ∧ s.regs 1 = 0 ∧ s.regs 7 = 0)
    (room : H.charge 32 ≤ H.room s.mem) (deep : 1192 ≤ depth) :
    Leads p lib s (HashReplied p H s) := by
  have f' := enter.frame
  have f := frame u f'
  have at_ := enter.run.pc
  have zero := And.intro enter.run.low enter.run.high
  have link := enter.canonical
  obtain ⟨sd, gd, dm⟩ := sink_apart (n := 864) (k := 32) f' marks sink (by omega) (by decide)
  have down := below (n := 864) f (by omega) (by decide)
  have high := args (k := 32) f (by decide)
  have flag := flag f marks
  have marked := whole_flag (n := 864) (k := 32) f marks (by omega) (by decide)
  obtain ⟨pc, r, g, m, fs⟩ := s
  dsimp only at *
  subst at_
  have code := prog.within loose
  have call : GoSha256.SumCall p m r msg := {
    link := link
    df := df
    zeroLow := zero.1
    zeroHigh := zero.2
    stack := down
    top := HashRanges.link f (by decide)
    args := high
    guard := guard f
    flag := flag
    room := HashRanges.room f rfl rfl (by omega)
    digest := ⟨sink.aligned, u.read sink.read⟩
    stream := sink.stream
    total := by omega
    apart := by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, List.Pairwise.nil]
      exact ⟨⟨whole_apart (n := 864) (k := 32) f (guard_off f) (by omega) (by decide), marked,
        sd⟩, ⟨guard_flag, gd⟩, dm.symm⟩ }
  refine (alone (GoSha256.leads_ask code.hash160.sha idle_frozen call nil.1 nil.2.1
    nil.2.2)).bind fun ⟨_, v, g', h, _⟩
    ⟨⟨at_, base, back, v4, _, v3, v1, _, v6, stage⟩, turn⟩ => ?_
  dsimp only at at_ base back v4 v3 v1 v6 stage turn
  subst at_
  obtain rfl := base.symm
  obtain ⟨-, top, kept, -, saved, ptr, size, cap, hash, changes⟩ := stage
  have slots {x : Word} (mine : H.records x) : Outside [(r 4 + 8#64, 32)] x := by
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact f'.held.off_high (off := 8) (f'.held.records x mine) (by dsimp only; omega)
  have first : GoEffect p writerAssert H (r 4) [(r 4 + 8#64, 32)] 0 m h :=
    effect (n := 864) f' marks low (by omega) (changes.mono (by simp)) fun _ => slots
  have still : Frozen (user p) m h := frozen_changes changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨down.write, high.write, flag.write⟩)
  have left : H.charge 32 ≤ H.room h := room.trans first.grown.room
  have spare : ∀ x, I x → Outside [(r 4 + 8#64, 32)] x := fun x mem => by
    simp only [Outside, List.mem_singleton, forall_eq]
    exact f'.spare (l := 8) (by dsimp only; omega) x mem
  have f1 := f'.after first spare
  have v46 : v 46 = 0 := (kept 46 (by decide)).trans zero.1
  have v47 : v 47 = 0 := (kept 47 (by decide)).trans zero.2
  obtain ⟨ready, some', all⟩ := grows ⟨btcdAMD64GrowSliceBase, v, g', h, fs⟩ rfl ⟨v46, v47⟩ v3 v1
    v6 left
  refine .call ready some' fun ⟨_, w, g2, heap, _⟩ reply => ?_
  obtain ⟨⟨at_, w4, w14, w46, w47⟩, ⟨base, turn'⟩, w3, w1, new, fixed, second⟩ := all _ reply
  dsimp only at at_ w4 w14 w46 w47 base turn' w3 w1 new fixed second
  rw [v4, back] at at_
  subst at_
  obtain rfl := base.symm
  rw [v4] at second w4
  have inner := second
  replace second : GoEffect p writerAssert H (r 4) [(r 4 + 8#64, 32)] (H.charge 32) h heap :=
    f1.lift (k := 232) (by dsimp only; omega) second fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .inl ⟨8, rfl, by change 8 + 40 ≤ 232; decide⟩
  have f2 := f1.after second spare
  have keep : Frozen (user q) m heap := fun x no => by
    have mine : ¬(p.writable x ∨ H.records x) := fun some => no ((grants x).mpr some)
    exact (fixed x (fun write => mine (.inl write)) fun own => mine (.inr own)).trans
      (still x fun write => mine (.inl write.2))
  have code2 := (prog.frozen keep).within loose
  have area := (f1.callee (k := 232) (d := 0) (top := 272) (by dsimp only; omega)
    (by dsimp only; omega) rfl).used.area
  have near {a : Word} {o k : Nat} (at_ : a = r 4 - 232#64 + word o) (lo : 48 ≤ o)
      (hi : o + k ≤ 272) : Span (fun x => heap x = h x) a k := by
    subst at_
    refine ⟨(area.field o k hi).1, fun i lt => inner.kept _ ((area.field o k hi).2 i lt) ?_⟩
    intro r' mem
    obtain rfl := List.mem_singleton.mp mem
    generalize r 4 - 232#64 = b
    simp only [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show (8 : Word).toNat = 8 from rfl]
    have := b.isLt
    omega
  have whole := (f1.callee (k := 864) (d := 0) (top := 904) (by dsimp only; omega)
    (by dsimp only; omega) rfl).used.area
  have gap : Apart (r 4 - 864#64, 904) (w 0, 32) := by
    intro x hit other
    obtain ⟨i, lt, rfl⟩ := other.offset
    obtain ⟨j, lt', eq⟩ := hit.offset
    exact new.free i lt ((eq ▸ whole.2 j lt' :) : H.Safe _ _ _).live
  have stage : GoSha256.SumStage p heap r msg w heap := {
    prog := code2.hash160.sha
    top := w4.trans (by bv_omega)
    kept := fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact w14.trans (kept 14 (by decide))
      · exact w46.trans zero.1.symm
      · exact w47.trans zero.2.symm
    df := by
      unfold Forward
      rw [turn', turn]
      exact df
    frame := by
      rw [← saved]
      exact read_keep (near (o := 224) (by bv_omega) (by decide)
        (by decide))
    ptr := by
      rw [← ptr]
      exact read_keep (near (o := 248) (by bv_omega) (by decide)
        (by decide))
    size := by
      rw [← size]
      exact read_keep (near (o := 256) (by bv_omega) (by decide)
        (by decide))
    cap := by
      rw [← cap]
      exact read_keep (near (o := 264) (by bv_omega) (by decide)
        (by decide))
    hash := by
      rw [← hash]
      exact Core.Sha.slice_congr fun i lt => (near (a := r 4 - 184#64) (o := 48) (k := 32)
        (by bv_omega) (by decide) (by decide)).2 i lt
    changes := .refl }
  have home : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
    refine (read_keep (near (o := 232) (by bv_omega) (by decide)
      (by decide))).trans (read_keep ?_)
    have area := f'.used.area
    refine ⟨by have := area.1; dsimp only at this; omega, fun i lt => ?_⟩
    refine first.kept _ (area.2 i (by dsimp only; omega)) fun r' mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    generalize r 4 = b
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    omega
  refine (alone (GoSha256.leads_grown (f := g) idle_frozen call nil.2.1 stage rfl
    ⟨⟨Nat.mod_one _, u.read new.read⟩, u.write new.write⟩ (two gap) home)).mono
    fun t ⟨done, turn2⟩ => ?_
  obtain ⟨q0, q3, q1, bytes⟩ := done.out
  dsimp only at q0 q3 q1 bytes turn2
  have writes := done.changes
  dsimp only at writes
  have third : GoEffect p writerAssert H (r 4) [(w 0, 32), (r 4 + 8#64, 32)] 0 heap t.mem := by
    refine effect (n := 864) f2 marks low (by omega) (writes.mono (by simp)) fun x mine => ?_
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · by_contra! inside
      have bad := new.free _ inside
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at bad
      exact bad (H.self h x mine)
    · exact slots mine _ mem
  have fresh : ∀ i, i < 32 → ¬H.live m (w 0 + word i) := fun i lt used =>
    new.free i lt (first.grown.live _ used)
  refine {
    back := returned_back (s := ⟨9498080#64, r, g, heap, fs⟩) zero done |> fun b => ?_
    still := ⟨done.tls, turn2.trans (turn'.trans turn)⟩
    fixed := fun x no user => ?_
    write := other (a := btcdAMD64ShaSumBase) rfl (by decide)
    sum := fun _ => ⟨q3.trans w3, q1 ▸ w1, q0.symm ▸ new.read, q0.symm ▸ fresh, ?_, ?_, ?_⟩
    sha256 := other (a := btcdAMD64ShaSumBase) rfl (by decide)
    ripemd160 := other (a := btcdAMD64ShaSumBase) rfl (by decide)
    sha1 := other (a := btcdAMD64ShaSumBase) rfl (by decide)
    hash160 := other (a := btcdAMD64ShaSumBase) rfl (by decide) }
  · unfold Back at b ⊢
    dsimp only at b ⊢
    exact home ▸ b
  · refine (frozen_changes (p := p) writes ?_ x fun write => no write.2).trans
      ((fixed x no user).trans (still x fun write => no write.2))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨down.write, high.write, u.write new.write⟩
  · rw [q0]
    exact fun i lt => third.grown.live _ (new.live i lt)
  · rw [q0, Core.Sha.argument_slice, sink.stream.finish]
    exact bytes
  · have all := (first.trans second).absorb fresh third
    rwa [Nat.zero_add, Nat.add_zero] at all

end BtcLean.Impl.ISA.X86.HashMachine
