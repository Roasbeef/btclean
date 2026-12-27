import BtcLean.Impl.ISA.RV64.SigCacheHash
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.SigCacheCompare
import BtcLean.Impl.ISA.X86.SigCacheHit

/-!
  # Every run of Exists on x86-64

  Exists returns one exactly if the map has an entry for the signature hash
  whose key and signature are those of the arguments. The contract for the
  lookup says that such an entry stands for a check that passes.

  Checked claims:
  * From the release of the lock on, a nonzero result means that the check
    passes.
  * Every run of the method returns, and a nonzero result means that the
    check passes. The run calls the runtime at most three times, so it takes
    at most three times the fee of one call from the heap.
  * The current words at a place in the frame are known words.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The current words at a place in the frame are known words. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.known {p : Permissions} {H : GoHeap} {L : Layout}
    {sp g : Word} {depth cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
    (h : Kept p H L sp g depth I start first l cost m) (o : Nat) (inner : o + 32 ≤ L.top) :
    Kept p H L sp g depth I start first (Taproot.quad o (Taproot.words m (sp + word o)) ++ l) cost
      m := by
  have at_ (i : Nat) : readLE m (sp + word (o + 8 * i)) 8 = Taproot.words m (sp + word o) i := by
    rw [Taproot.words, BitVec.add_assoc]
    exact congrArg (fun x => readLE m (sp + x) 8) (BitVec.ofNat_add _ _)
  have cases_ {q : Nat × Nat × Word}
      (mem : q ∈ Taproot.quad o (Taproot.words m (sp + word o)) ++ l) :
      q ∈ l ∨ ∃ i, i < 4 ∧ q = (o + 8 * i, 8, Taproot.words m (sp + word o) i) := by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [Taproot.quad, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      exacts [.inr ⟨0, by decide, rfl⟩, .inr ⟨1, by decide, rfl⟩, .inr ⟨2, by decide, rfl⟩,
        .inr ⟨3, by decide, rfl⟩]
    exact .inl mem
  refine { h with holds := fun q mem => ?_, inside := fun q mem => ?_ }
  · rcases cases_ mem with mem | ⟨i, _, rfl⟩
    exacts [h.holds q mem, at_ i]
  · rcases cases_ mem with mem | ⟨i, small, rfl⟩
    · exact h.inside q mem
    dsimp only
    omega

namespace Exists

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee depth : Nat} {sc M : Word}
  {I : Word → Prop} {start : Memory} {s : State} {hash sig key : List UInt8}

/-- The known words from the release of the lock on: the entry, the saved
arguments and the return address. -/
abbrev compared (x : Nat → Word) (sc c cn k kn link : Word) : Fields :=
  six 32 x ++ saved sc c cn k kn link

/-- From the release of the lock to the return the method compares the entry
with its arguments. A nonzero result means that the check passes. -/
theorem judged {sp g sc c cn k kn link : Word} {D cost : Nat} {m : Memory} {x : Nat → Word}
    {t : State}
    (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost t.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ D) (compares : Compares p lib H)
    (equal : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual))
    (body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody))
    (run : Runs (here + 251) sp g t) (sigLen : cn = word sig.length)
    (keyLen : kn = word key.length) (sigWide : sig.length < 2 ^ 64)
    (keyWide : key.length < 2 ^ 64)
    (sigSource : Source p H ⟨sp, D, layout.top⟩ m c sig.length)
    (keySource : Source p H ⟨sp, D, layout.top⟩ m k key.length)
    (sigBytes : Stored c sig m) (keyBytes : Stored k key m)
    (hit : (t.regs 3).truncate 8 ≠ 0 → ∃ sig' key', Hit p H sp D m hash x sig' key') :
    Served p lib (fun u => Runs (here + 348) sp g u ∧
      Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem ∧
        ((u.regs 0).truncate 8 ≠ 0 → Valid hash sig key)) t := by
  -- The bytes of a source stay the same.
  have still {q : Memory} {a : Word} {bytes : List UInt8}
      (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost q)
      (source : Source p H ⟨sp, D, layout.top⟩ m a bytes.length) (value : Stored a bytes m) :
      Stored a bytes q := fun i hi => (h.same source i hi).trans (value i hi)
  refine Served.block (keys (k := k) (kn := kn) h code user deep run (fun q mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at mem ⊢
    tauto)) fun t1 h1 => ?_
  rcases h1 with ⟨h1, run1, zero⟩ | ⟨some', h1⟩
  · exact .done ⟨run1, h1, fun bad => absurd zero bad⟩
  obtain ⟨sig', key', hit⟩ := hit some'
  -- After the comparison of the keys.
  have rest {u : State}
      (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem)
      (run : Runs (here + 295) sp g u) (good : (u.regs 0).truncate 8 ≠ 0 → key' = key) :
      Served p lib (fun u => Runs (here + 348) sp g u ∧
        Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem ∧
          ((u.regs 0).truncate 8 ≠ 0 → Valid hash sig key)) u := by
    refine Served.block (signatures (c := c) (cn := cn) h code user deep run (fun q mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at mem ⊢
      tauto)) fun t2 h2 => ?_
    rcases h2 with ⟨h2, run2, zero⟩ | ⟨yes, lens, m2, h2, at2, y0, y3, y1⟩
    · exact .done ⟨run2, h2, fun bad => absurd zero bad⟩
    have even : sig.length = sig'.length := by
      have eq := congrArg BitVec.toNat (sigLen.symm.trans (lens.symm.trans hit.sigSize))
      have := hit.small.1
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
      omega
    refine h2.compare compares at2 equal body deep (by decide) y0 y3 (y1.trans hit.sigSize)
      (by have := hit.small.1; omega) even (h2.source hit.sigSource) (h2.source sigSource)
      (still h2 hit.sigSource hit.sigBytes) (still h2 sigSource sigBytes) fun t3 run3 bit h3 => ?_
    refine Served.block (last h3 code run3) fun t4 ⟨run4, same, mem⟩ =>
      .done ⟨run4, mem ▸ h3, ?_⟩
    rw [same, bit]
    split
    · rename_i eq
      exact fun _ => good yes ▸ eq ▸ hit.valid
    exact fun bad => absurd rfl bad
  rcases h1 with ⟨h1, run1, zero⟩ | ⟨lens, m1, h1, at1, y0, y3, y1⟩
  · exact rest h1 run1 fun bad => absurd zero bad
  have even : key.length = key'.length := by
    have eq := congrArg BitVec.toNat (keyLen.symm.trans (lens.symm.trans hit.keySize))
    have := hit.small.2
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    omega
  refine h1.compare compares at1 equal body deep (by decide) y0 y3 (y1.trans hit.keySize)
    (by have := hit.small.2; omega) even (h1.source hit.keySource) (h1.source keySource)
    (still h1 hit.keySource hit.keyBytes) (still h1 keySource keyBytes) fun t2 run2 bit h2 => ?_
  refine rest h2 run2 fun yes => ?_
  rw [bit] at yes
  by_contra ne
  simp only [ne, ↓reduceIte] at yes
  exact yes rfl

/-- The low byte of a byte that was widened. -/
theorem low_byte (x : Word) : (BitVec.zeroExtend 64 (x.truncate 8)).truncate 8 = x.truncate 8 := by
  bv_decide

/-- The hash in the frame of the method is the argument of the lookup. -/
theorem lookup_hash (sp : Word) : sp + 144 = sp - 8 + 152 ∧ sp - 8 + 152 = sp + word 144 := by
  rw [word]
  constructor <;> bv_decide

/-- Every run of the method with a signature and a key as slices. A nonzero low
byte of the result means that the check passes. -/
theorem run (tools : CacheTools p lib H d fee sc M) (cache : CacheObject p H I start sc M)
    (code : ∀ t ∈ existsCodes, Linked p I start t) (compares : Compares p lib H)
    (user : Canonical p) (deep : 144 + d ≤ depth)
    (enter : GoEnter p H depth slots here btcdAMD64SigCacheExists I start s) (at_ : s.regs 0 = sc)
    (size : hash.length = 32) (value : Stored (s.regs 4 + 8) hash s.mem)
    (sigArg : SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) sig)
    (keyArg : SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) key)
    (room : 3 * fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ ((t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (3 * fee) s.mem t.mem)
      s := by
  have main : Coded p I start := code _ (.head _)
  have opened := Kept.opening (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  obtain ⟨sp, down⟩ : ∃ sp, s.regs 4 - word 136 = sp := ⟨_, rfl⟩
  rw [down] at opened
  have rise : s.regs 4 = sp + word 136 := by rw [← down, BitVec.sub_add_cancel]
  have back : s.regs 4 + 8 = sp + word 144 := by rw [rise, word, word]; bv_decide
  have run : Runs here (sp + word 136) (s.regs 14) s := rise ▸ enter.run
  rw [back] at value
  -- The arguments as sources for the frame.
  have callee : StackArea.callee ⟨s.regs 4, depth, slots⟩ 136 (depth - 136) 232 =
      ⟨sp, depth - 136, 232⟩ := by rw [← down]; rfl
  have sigSource : Source p H ⟨sp, depth - 136, 232⟩ s.mem (s.regs 3) sig.length := by
    have h := sigArg.source.callee enter.frame.held (k := 136) (d := depth - 136) (top := 232)
      (by dsimp only; omega) (show 232 ≤ 136 + 96 by decide)
    rwa [callee] at h
  have keySource : Source p H ⟨sp, depth - 136, 232⟩ s.mem (s.regs 6) key.length := by
    have h := keyArg.source.callee enter.frame.held (k := 136) (d := depth - 136) (top := 232)
      (by dsimp only; omega) (show 232 ≤ 136 + 96 by decide)
    rwa [callee] at h
  -- The return with a result that is right.
  have home {l : Fields} {cost : Nat} {t : State}
      (b : Kept p H layout sp (s.regs 14) (depth - 136) I start s.mem l cost t.mem)
      (known : (136, 8, readLE s.mem (s.regs 4) 8) ∈ l) (run : Runs (here + 348) sp (s.regs 14) t)
      (le : cost ≤ 3 * fee) (good : (t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) :
      Served p lib (fun t => Back s t ∧ ((t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (3 * fee) s.mem t.mem)
        t := by
    refine .block (leave b main user enter.canonical run known) fun u ⟨run, same, mem⟩ => .done ?_
    rw [← down] at b
    refine ⟨?_, by rw [same]; exact good, ?_⟩
    · rw [Back, back]
      exact run
    · rw [mem]
      exact Kept.close enter (b.weaken le) (show 136 ≤ depth by omega)
  -- From the lookup on.
  have locked {cost : Nat} {t : State}
      (b : Kept p H layout sp (s.regs 14) (depth - 136) I start s.mem
        (Taproot.quad 144 (Taproot.words s.mem (sp + word 144)) ++
          saved sc (s.regs 3) (s.regs 1) (s.regs 6) (s.regs 8) (readLE s.mem (s.regs 4) 8))
        cost t.mem) (le : cost ≤ fee)
      (run : Runs (here + 101) sp (s.regs 14) t) (r0 : t.regs 0 = sc) :
      Served p lib (fun t => Back s t ∧ ((t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (3 * fee) s.mem t.mem)
        t := by
    refine .block (look b main user (by omega) run r0 cache (of_decide_eq_true rfl))
      fun t1 ⟨m1, c1, at1, y0, y3, y1⟩ => ?_
    have e1 := c1.entered at1 (by omega)
    have left1 := e1.effect.grown.room
    have stack1 : t1.regs 4 = sp - 8 := at1.1.stack
    have up : sp - 8 + 152 = sp + word 144 := (lookup_hash sp).2
    have up' : sp + 144 = sp - 8 + 152 := (lookup_hash sp).1
    have hash1 : Stored (t1.regs 4 + 152) hash t1.mem := by
      rw [stack1, up]
      exact RV64.SigCache.stored_quad e1.holds (fun _ => List.mem_append_left _) size value
    refine c1.ask at1 (tools.find hash size) (code _ (by simp [existsCodes])) (by omega)
      (by decide) (by decide) ⟨y0, y3, by rw [y1, stack1, up'], hash1⟩ (by omega)
      fun t2 run2 ⟨spares, read2, far2, hit2⟩ => ?_
    have c2 := c1.left at1 (by omega) spares (of_decide_eq_true rfl) (by decide)
    rw [stack1, BitVec.sub_add_cancel] at far2 hit2
    have left2 := c2.effect.grown.room
    refine .block (fetch (sc := sc) c2.rebase main user run2 read2 far2 (of_decide_eq_true rfl)
      (by simp))
      fun t3 ⟨c3, run3, w0, w3⟩ => ?_
    refine c3.tally user tools.leave (Linked.part (sub := counterAdd) main 224 (by decide)
      (by decide +kernel)) run3 (by rw [w0]) cache.tally cache.counter cache.shared
      fun t4 run4 same4 _ c4 => ?_
    replace run4 : Runs (here + 229) sp (s.regs 14) t4 :=
      ⟨run4.pc.trans (by decide), run4.stack, run4.thread, run4.low, run4.high⟩
    -- The words of a found entry.
    have hit (yes : (t2.regs 3).truncate 8 ≠ 0) : ∃ sig' key',
        Hit p H sp (depth - 136) t2.mem hash (valueWords t2.mem (t2.regs 0)) sig' key' := by
      obtain ⟨sig', key', entry, valid, small⟩ := hit2 yes
      have x0 : valueWords t2.mem (t2.regs 0) 0 = readLE t2.mem (t2.regs 0) 8 :=
        congrArg (readLE t2.mem · 8) (BitVec.add_zero _)
      have x3 : valueWords t2.mem (t2.regs 0) 3 = readLE t2.mem (t2.regs 0 + 24) 8 := rfl
      have x4 : valueWords t2.mem (t2.regs 0) 4 = readLE t2.mem (t2.regs 0 + 24 + 8) 8 :=
        by rw [BitVec.add_assoc]; rfl
      exact ⟨sig', key', entry.sig.size, x4.trans entry.key.size,
        by rw [x0]; exact Fixed.source c2.frame entry.sig.span,
        by rw [x3]; exact Fixed.source c2.frame entry.key.span,
        by rw [x0]; exact RV64.SigCache.stored_slice entry.sig.bytes,
        by rw [x3]; exact RV64.SigCache.stored_slice entry.key.bytes, valid, small⟩
    -- From the comparison on.
    have rest {l : Fields} {cost' : Nat} {u : State}
        (b : Kept p H layout sp (s.regs 14) (depth - 136) I start t2.mem l cost' u.mem)
        (sub : ∀ q ∈ compared (valueWords t2.mem (t2.regs 0)) sc (s.regs 3) (s.regs 1) (s.regs 6)
          (s.regs 8) (readLE s.mem (s.regs 4) 8), q ∈ l)
        (le' : cost' ≤ fee) (run : Runs (here + 251) sp (s.regs 14) u)
        (bit : (u.regs 3).truncate 8 = (t2.regs 3).truncate 8) :
        Served p lib (fun t => Back s t ∧ ((t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) ∧
          GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (3 * fee) s.mem t.mem)
          u := by
      have keep {a : Word} {bytes : List UInt8}
          (source : Source p H ⟨sp, depth - 136, layout.top⟩ s.mem a bytes.length)
          (value : Stored a bytes s.mem) : Stored a bytes t2.mem := fun i hi =>
        (c2.same source i hi).trans (value i hi)
      refine (judged (b.forget sub) main user (by omega) compares (code _ (by simp [existsCodes]))
        (code _ (by simp [existsCodes])) run sigArg.size keyArg.size
        (sigArg.room.trans_lt (s.regs 7).isLt) (keyArg.room.trans_lt (s.regs 9).isLt)
        (c2.source sigSource) (c2.source keySource)
        (keep sigSource (RV64.SigCache.stored_slice sigArg.bytes))
        (keep keySource (RV64.SigCache.stored_slice keyArg.bytes))
        fun yes => hit (bit ▸ yes)).bind fun v ⟨run6, c6, good⟩ => ?_
      exact home (c2.join c6) (by simp) run6 (by omega) good
    refine .block (released (sc := sc) c4 main user (by omega) run4
      ((same4 0 (by decide)).trans w0) (of_decide_eq_true rfl)) fun t5 h5 => ?_
    rcases h5 with ⟨c5, run5, same5⟩ | ⟨m5, c5, at5, z0⟩
    · refine rest c5 (fun q mem => ?_) (Nat.zero_le _) run5
        (by rw [same5, same4 3 (by decide), w3])
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_left _ mem)
      exact List.mem_append_right _ (List.mem_append_right _ mem)
    have e5 := c5.entered at5 (by omega)
    have left5 := e5.effect.grown.room
    refine c5.ask at5 tools.wake (code _ (by simp [existsCodes])) (by omega) (by decide)
      (by decide) z0 (by omega) fun t6 run6 spares6 => ?_
    have c6 := c5.left at5 (by omega) spares6 (of_decide_eq_true rfl) (by decide)
    refine .block (woken c6 main user run6 (.head _)) fun t7 ⟨c7, run7, z3⟩ => ?_
    refine rest c7 (fun q mem => ?_) (by omega) run7
      (by rw [z3, same4 3 (by decide), w3, low_byte])
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ mem))
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ mem))
  refine .block (invoke (opened.known 144 (by decide)) main user run at_ rfl rfl rfl rfl)
    fun t1 ⟨c1, run1, x0⟩ => ?_
  refine c1.tally user tools.enter (Linked.part (sub := counterAdd) main 69 (by decide)
    (by decide +kernel)) run1 (by rw [x0]) cache.tally cache.counter cache.shared
    fun t2 run2 same2 _ c2 => ?_
  replace run2 : Runs (here + 74) sp (s.regs 14) t2 :=
    ⟨run2.pc.trans (by decide), run2.stack, run2.thread, run2.low, run2.high⟩
  refine .block (counted c2 main user (by omega) run2 ((same2 0 (by decide)).trans x0))
    fun t3 h3 => ?_
  rcases h3 with ⟨c3, run3, y0⟩ | ⟨m3, c3, at3, y0⟩
  · exact locked c3 (Nat.zero_le _) run3 y0
  have left3 := (c3.entered at3 (by omega)).effect.grown.room
  refine c3.ask at3 tools.wait (code _ (by simp [existsCodes])) (by omega) (by decide) (by decide)
    y0 (by omega) fun t4 run4 spares4 => ?_
  have c4 := c3.left at3 (by omega) spares4 (of_decide_eq_true rfl) (by decide)
  exact .block (waited c4 main user run4 (by simp)) fun t5 ⟨c5, run5, y0⟩ =>
    locked c5 (by omega) run5 y0

end Exists

end BtcLean.Impl.ISA.X86.SigCache
